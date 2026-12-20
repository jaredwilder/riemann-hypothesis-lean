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

namespace RB_T120_c80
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

theorem pt0 : ((6819926909/10000000000) ≤ Real.cos (105/128) ∧ Real.cos (105/128) ≤ (681992691/1000000000)) ∧ ((7313589881/10000000000) ≤ Real.sin (105/128) ∧ Real.sin (105/128) ≤ (3656794941/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (133/256) 133 256 (11703757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 132 256 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2672165247/10000000000) ≤ Real.cos (2663/2048) ∧ Real.cos (2663/2048) ≤ (20876291/78125000)) ∧ ((1204545641/1250000000) ≤ Real.sin (2663/2048) ∧ Real.sin (2663/2048) ≤ (9636365129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (133/256) 133 256 (9480699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 132 256 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-697719391/10000000000) ≤ Real.cos (105/64) ∧ Real.cos (105/64) ≤ (-69771939/1000000000)) ∧ ((4987814843/5000000000) ≤ Real.sin (105/64) ∧ Real.sin (105/64) ≤ (9975629687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (133/256) 133 256 (4082261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 132 256 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-3278140421/10000000000) ≤ Real.cos (3901/2048) ∧ Real.cos (3901/2048) ≤ (-163907021/500000000)) ∧ ((2361855671/2500000000) ≤ Real.sin (3901/2048) ∧ Real.sin (3901/2048) ≤ (1889484537/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (133/256) 133 256 (7270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 132 256 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-5225245083/10000000000) ≤ Real.cos (4343/2048) ∧ Real.cos (4343/2048) ≤ (-2612622541/5000000000)) ∧ ((1705248531/2000000000) ≤ Real.sin (4343/2048) ∧ Real.sin (4343/2048) ≤ (266445083/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (133/256) 133 256 (6613721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 132 256 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-6686757089/10000000000) ≤ Real.cos (4717/2048) ∧ Real.cos (4717/2048) ≤ (-208961159/312500000)) ∧ ((148710833/200000000) ≤ Real.sin (4717/2048) ∧ Real.sin (4717/2048) ≤ (7435541651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (133/256) 133 256 (1526177/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 132 256 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3887338899/5000000000) ≤ Real.cos (5041/2048) ∧ Real.cos (5041/2048) ≤ (-7774677797/10000000000)) ∧ ((3144613853/5000000000) ≤ Real.sin (5041/2048) ∧ Real.sin (5041/2048) ≤ (6289227707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (133/256) 133 256 (5695557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 132 256 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-8571906579/10000000000) ≤ Real.cos (2663/1024) ∧ Real.cos (2663/1024) ≤ (-4285953289/5000000000)) ∧ ((5149992001/10000000000) ≤ Real.sin (2663/1024) ∧ Real.sin (2663/1024) ≤ (2574996001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (133/256) 133 256 (1339371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 132 256 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-4572562651/5000000000) ≤ Real.cos (5581/2048) ∧ Real.cos (5581/2048) ≤ (-9145125301/10000000000)) ∧ ((4045575757/10000000000) ≤ Real.sin (5581/2048) ∧ Real.sin (5581/2048) ≤ (2022787879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (133/256) 133 256 (5072107/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 132 256 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-954235921/1000000000) ≤ Real.cos (1453/512) ∧ Real.cos (1453/512) ≤ (-9542359209/10000000000)) ∧ ((598109713/2000000000) ≤ Real.sin (1453/512) ∧ Real.sin (1453/512) ≤ (1495274283/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (133/256) 133 256 (2413535/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 132 256 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9799323157/10000000000) ≤ Real.cos (6023/2048) ∧ Real.cos (6023/2048) ≤ (-2449830789/2500000000)) ∧ ((398661043/2000000000) ≤ Real.sin (6023/2048) ∧ Real.sin (6023/2048) ≤ (15572697/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (133/256) 133 256 (576715/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 132 256 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4971963729/5000000000) ≤ Real.cos (6217/2048) ∧ Real.cos (6217/2048) ≤ (-9943927457/10000000000)) ∧ ((1057500221/10000000000) ≤ Real.sin (6217/2048) ∧ Real.sin (6217/2048) ≤ (528750111/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (133/256) 133 256 (4425795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 132 256 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9998369679/10000000000) ≤ Real.cos (6397/2048) ∧ Real.cos (6397/2048) ≤ (-4999184839/5000000000)) ∧ ((4514129/250000000) ≤ Real.sin (6397/2048) ∧ Real.sin (6397/2048) ≤ (180565161/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (133/256) 133 256 (2129317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 132 256 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9979854743/10000000000) ≤ Real.cos (1641/512) ∧ Real.cos (1641/512) ≤ (-4989927371/5000000000)) ∧ ((-634428347/10000000000) ≤ Real.sin (1641/512) ∧ Real.sin (1641/512) ≤ (-317214173/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (133/256) 133 256 (4108691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 132 256 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-2475489161/2500000000) ≤ Real.cos (6721/2048) ∧ Real.cos (6721/2048) ≤ (-9901956643/10000000000)) ∧ ((-1396873161/10000000000) ≤ Real.sin (6721/2048) ∧ Real.sin (6721/2048) ≤ (-34921829/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (133/256) 133 256 (3973211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 132 256 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-9776282443/10000000000) ≤ Real.cos (1717/512) ∧ Real.cos (1717/512) ≤ (-4888141221/5000000000)) ∧ ((-525850597/2500000000) ≤ Real.sin (1717/512) ∧ Real.sin (1717/512) ≤ (-2103402387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (133/256) 133 256 (962505/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 132 256 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9612470573/10000000000) ≤ Real.cos (3503/1024) ∧ Real.cos (3503/1024) ≤ (-2403117643/2500000000)) ∧ ((-2756884019/10000000000) ≤ Real.sin (3503/1024) ∧ Real.sin (3503/1024) ≤ (-1378442009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (133/256) 133 256 (934343/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 132 256 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9416589131/10000000000) ≤ Real.cos (7137/2048) ∧ Real.cos (7137/2048) ≤ (-941658913/1000000000)) ∧ ((-134627481/400000000) ≤ Real.sin (7137/2048) ∧ Real.sin (7137/2048) ≤ (-210355439/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (133/256) 133 256 (3633851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 132 256 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9193757099/10000000000) ≤ Real.cos (3631/1024) ∧ Real.cos (3631/1024) ≤ (-4596878549/5000000000)) ∧ ((-3933806099/10000000000) ≤ Real.sin (3631/1024) ∧ Real.sin (3631/1024) ≤ (-1966903049/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (133/256) 133 256 (3538293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3579947/16777216) :=
  rpow_hi 20 (by norm_num) (33/64) 132 256 (3579947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-8951971419/10000000000) ≤ Real.cos (1845/512) ∧ Real.cos (1845/512) ≤ (-4475985709/5000000000)) ∧ ((-891340737/2000000000) ≤ Real.sin (1845/512) ∧ Real.sin (1845/512) ≤ (-1114175921/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (133/256) 133 256 (862433/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (54547/262144) :=
  rpow_hi 21 (by norm_num) (33/64) 132 256 (54547/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-271642843/312500000) ≤ Real.cos (7493/2048) ∧ Real.cos (7493/2048) ≤ (-347702839/400000000)) ∧ ((-2471801461/5000000000) ≤ Real.sin (7493/2048) ∧ Real.sin (7493/2048) ≤ (-4943602921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (133/256) 133 256 (841839/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1704133/8388608) :=
  rpow_hi 22 (by norm_num) (33/64) 132 256 (1704133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-2105635841/2500000000) ≤ Real.cos (475/128) ∧ Real.cos (475/128) ≤ (-8422543363/10000000000)) ∧ ((-2695401793/5000000000) ≤ Real.sin (475/128) ∧ Real.sin (475/128) ≤ (-1078160717/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (133/256) 133 256 (3290481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (832759/4194304) :=
  rpow_hi 23 (by norm_num) (33/64) 132 256 (832759/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-4069025919/5000000000) ≤ Real.cos (963/256) ∧ Real.cos (963/256) ≤ (-8138051837/10000000000)) ∧ ((-5811377831/10000000000) ≤ Real.sin (963/256) ∧ Real.sin (963/256) ≤ (-581137783/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (133/256) 133 256 (804631/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3258733/16777216) :=
  rpow_hi 24 (by norm_num) (33/64) 132 256 (3258733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-7847733729/10000000000) ≤ Real.cos (7803/2048) ∧ Real.cos (7803/2048) ≤ (-245241679/312500000)) ∧ ((-247913131/400000000) ≤ Real.sin (7803/2048) ∧ Real.sin (7803/2048) ≤ (-3098914137/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (133/256) 133 256 (3150983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1595429/8388608) :=
  rpow_hi 25 (by norm_num) (33/64) 132 256 (1595429/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-1887974581/2500000000) ≤ Real.cos (3949/1024) ∧ Real.cos (3949/1024) ≤ (-7551898323/10000000000)) ∧ ((-3277530767/5000000000) ≤ Real.sin (3949/1024) ∧ Real.sin (3949/1024) ≤ (-6555061533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (133/256) 133 256 (3087427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (48859/262144) :=
  rpow_hi 26 (by norm_num) (33/64) 132 256 (48859/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-362663771/500000000) ≤ Real.cos (7989/2048) ∧ Real.cos (7989/2048) ≤ (-7253275419/10000000000)) ∧ ((-6884039199/10000000000) ≤ Real.sin (7989/2048) ∧ Real.sin (7989/2048) ≤ (-3442019599/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (133/256) 133 256 (378435/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1533357/8388608) :=
  rpow_hi 27 (by norm_num) (33/64) 132 256 (1533357/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-1390174599/2000000000) ≤ Real.cos (8077/2048) ∧ Real.cos (8077/2048) ≤ (-3475436497/5000000000)) ∧ ((-1797313353/2500000000) ≤ Real.sin (8077/2048) ∧ Real.sin (8077/2048) ≤ (-7189253411/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (133/256) 133 256 (46419/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3009743/16777216) :=
  rpow_hi 28 (by norm_num) (33/64) 132 256 (3009743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-3323295357/5000000000) ≤ Real.cos (4081/1024) ∧ Real.cos (4081/1024) ≤ (-6646590713/10000000000)) ∧ ((-3735733927/5000000000) ≤ Real.sin (4081/1024) ∧ Real.sin (4081/1024) ≤ (-7471467853/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (133/256) 133 256 (2917145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1477887/8388608) :=
  rpow_hi 29 (by norm_num) (33/64) 132 256 (1477887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-6338417199/10000000000) ≤ Real.cos (8245/2048) ∧ Real.cos (8245/2048) ≤ (-3169208599/5000000000)) ∧ ((-3867313907/5000000000) ≤ Real.sin (8245/2048) ∧ Real.sin (8245/2048) ≤ (-7734627813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (358277/2097152) ≤ (((30:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (133/256) 133 256 (358277/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2904555/16777216) :=
  rpow_hi 30 (by norm_num) (33/64) 132 256 (2904555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-754427357/1250000000) ≤ Real.cos (2081/512) ∧ Real.cos (2081/512) ≤ (-1207083771/2000000000)) ∧ ((-398665647/500000000) ≤ Real.sin (2081/512) ∧ Real.sin (2081/512) ≤ (-7973312939/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (1408901/8388608) ≤ (((31:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (133/256) 133 256 (1408901/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (713965/4194304) :=
  rpow_hi 31 (by norm_num) (33/64) 132 256 (713965/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-1432861579/2500000000) ≤ Real.cos (8401/2048) ∧ Real.cos (8401/2048) ≤ (-1146289263/2000000000)) ∧ ((-8194542277/10000000000) ≤ Real.sin (8401/2048) ∧ Real.sin (8401/2048) ≤ (-2048635569/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2771705/16777216) ≤ (((32:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (133/256) 133 256 (2771705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2809489/16777216) :=
  rpow_hi 32 (by norm_num) (33/64) 132 256 (2809489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 134 256 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((2:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5851881/8388608) :=
  rpow_hi 2 (by norm_num) (133/256) 133 256 (5851881/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 134 256 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((3:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (18517/32768) :=
  rpow_hi 3 (by norm_num) (133/256) 133 256 (18517/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 134 256 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((4:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (8164527/16777216) :=
  rpow_hi 4 (by norm_num) (133/256) 133 256 (8164527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 134 256 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((5:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3635409/8388608) :=
  rpow_hi 5 (by norm_num) (133/256) 133 256 (3635409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 134 256 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((6:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3306863/8388608) :=
  rpow_hi 6 (by norm_num) (133/256) 133 256 (3306863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 134 256 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((7:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (6104713/16777216) :=
  rpow_hi 7 (by norm_num) (133/256) 133 256 (6104713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 134 256 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((8:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2847781/8388608) :=
  rpow_hi 8 (by norm_num) (133/256) 133 256 (2847781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 134 256 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((9:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5357489/16777216) :=
  rpow_hi 9 (by norm_num) (133/256) 133 256 (5357489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 134 256 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((10:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (317007/1048576) :=
  rpow_hi 10 (by norm_num) (133/256) 133 256 (317007/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 134 256 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((11:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4827075/16777216) :=
  rpow_hi 11 (by norm_num) (133/256) 133 256 (4827075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 134 256 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((12:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4613725/16777216) :=
  rpow_hi 12 (by norm_num) (133/256) 133 256 (4613725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 134 256 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((13:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (553225/2097152) :=
  rpow_hi 13 (by norm_num) (133/256) 133 256 (553225/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 134 256 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((14:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4258639/16777216) :=
  rpow_hi 14 (by norm_num) (133/256) 133 256 (4258639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 134 256 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((15:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (513587/2097152) :=
  rpow_hi 15 (by norm_num) (133/256) 133 256 (513587/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 134 256 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((16:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (124163/524288) :=
  rpow_hi 16 (by norm_num) (133/256) 133 256 (124163/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 134 256 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((17:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3850025/16777216) :=
  rpow_hi 17 (by norm_num) (133/256) 133 256 (3850025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 134 256 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((18:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3737377/16777216) :=
  rpow_hi 18 (by norm_num) (133/256) 133 256 (3737377/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 134 256 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((19:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (56779/262144) :=
  rpow_hi 19 (by norm_num) (133/256) 133 256 (56779/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (67/128) 134 256 (3497129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((20:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1769149/8388608) :=
  rpow_hi 20 (by norm_num) (133/256) 133 256 (1769149/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (67/128) 134 256 (852237/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((21:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3449737/16777216) :=
  rpow_hi 21 (by norm_num) (133/256) 133 256 (3449737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (67/128) 134 256 (1663471/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((22:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3367361/16777216) :=
  rpow_hi 22 (by norm_num) (133/256) 133 256 (3367361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (67/128) 134 256 (3250425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((23:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1645243/8388608) :=
  rpow_hi 23 (by norm_num) (133/256) 133 256 (1645243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (67/128) 134 256 (3178815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((24:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3218529/16777216) :=
  rpow_hi 24 (by norm_num) (133/256) 133 256 (3218529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (67/128) 134 256 (3111611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((25:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (787747/4194304) :=
  rpow_hi 25 (by norm_num) (133/256) 133 256 (787747/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (67/128) 134 256 (1524191/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((26:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (385929/2097152) :=
  rpow_hi 26 (by norm_num) (133/256) 133 256 (385929/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (67/128) 134 256 (2988753/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((27:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3027485/16777216) :=
  rpow_hi 27 (by norm_num) (133/256) 133 256 (3027485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (2932397/16777216) ≤ (((28:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (67/128) 134 256 (2932397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((28:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2970821/16777216) :=
  rpow_hi 28 (by norm_num) (133/256) 133 256 (2970821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((6794889499/10000000000) ≤ Real.cos (1687/2048) ∧ Real.cos (1687/2048) ≤ (13589779/20000000)) ∧ ((1834214353/2500000000) ≤ Real.sin (1687/2048) ∧ Real.sin (1687/2048) ≤ (7336857413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((2620369131/10000000000) ≤ Real.cos (1337/1024) ∧ Real.cos (1337/1024) ≤ (655092283/2500000000)) ∧ ((9650578511/10000000000) ≤ Real.sin (1337/1024) ∧ Real.sin (1337/1024) ≤ (603161157/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((-765895339/10000000000) ≤ Real.cos (1687/1024) ∧ Real.cos (1687/1024) ≤ (-382947669/5000000000)) ∧ ((4985313539/5000000000) ≤ Real.sin (1687/1024) ∧ Real.sin (1687/1024) ≤ (9970627079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((-167592381/500000000) ≤ Real.cos (3917/2048) ∧ Real.cos (3917/2048) ≤ (-3351847619/10000000000)) ∧ ((4710762081/5000000000) ≤ Real.sin (3917/2048) ∧ Real.sin (3917/2048) ≤ (9421524163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((-5295838729/10000000000) ≤ Real.cos (545/256) ∧ Real.cos (545/256) ≤ (-661979841/1250000000)) ∧ ((8482575797/10000000000) ≤ Real.sin (545/256) ∧ Real.sin (545/256) ≤ (4241287899/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-422215651/625000000) ≤ Real.cos (37/16) ∧ Real.cos (37/16) ≤ (-1351090083/2000000000)) ∧ ((7373187213/10000000000) ≤ Real.sin (37/16) ∧ Real.sin (37/16) ≤ (3686593607/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((-7835724339/10000000000) ≤ Real.cos (5061/2048) ∧ Real.cos (5061/2048) ≤ (-3917862169/5000000000)) ∧ ((6213004433/10000000000) ≤ Real.sin (5061/2048) ∧ Real.sin (5061/2048) ≤ (3106502217/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((-2156065639/2500000000) ≤ Real.cos (5347/2048) ∧ Real.cos (5347/2048) ≤ (-1724852511/2000000000)) ∧ ((202473091/400000000) ≤ Real.sin (5347/2048) ∧ Real.sin (5347/2048) ≤ (1265456819/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((-4594990679/5000000000) ≤ Real.cos (1401/512) ∧ Real.cos (1401/512) ≤ (-9189981357/10000000000)) ∧ ((1971309377/5000000000) ≤ Real.sin (1401/512) ∧ Real.sin (1401/512) ≤ (788523751/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((-2394187171/2500000000) ≤ Real.cos (1459/512) ∧ Real.cos (1459/512) ≤ (-9576748683/10000000000)) ∧ ((143926063/500000000) ≤ Real.sin (1459/512) ∧ Real.sin (1459/512) ≤ (2878521261/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((-9822008809/10000000000) ≤ Real.cos (6047/2048) ∧ Real.cos (6047/2048) ≤ (-1227751101/1250000000)) ∧ ((939167579/5000000000) ≤ Real.sin (6047/2048) ∧ Real.sin (6047/2048) ≤ (1878335159/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((-1991219041/2000000000) ≤ Real.cos (3121/1024) ∧ Real.cos (3121/1024) ≤ (-2489023801/2500000000)) ∧ ((468019307/5000000000) ≤ Real.sin (3121/1024) ∧ Real.sin (3121/1024) ≤ (187207723/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((-9999828861/10000000000) ≤ Real.cos (3211/1024) ∧ Real.cos (3211/1024) ≤ (-499991443/500000000)) ∧ ((58504327/10000000000) ≤ Real.sin (3211/1024) ∧ Real.sin (3211/1024) ≤ (7313041/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((-1246374559/1250000000) ≤ Real.cos (3295/1024) ∧ Real.cos (3295/1024) ≤ (-9970996471/10000000000)) ∧ ((-761071193/10000000000) ≤ Real.sin (3295/1024) ∧ Real.sin (3295/1024) ≤ (-95133899/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((-2470856359/2500000000) ≤ Real.cos (6747/2048) ∧ Real.cos (6747/2048) ≤ (-1976685087/2000000000)) ∧ ((-380616413/2500000000) ≤ Real.sin (6747/2048) ∧ Real.sin (6747/2048) ≤ (-1522465651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((-4873851631/5000000000) ≤ Real.cos (6895/2048) ∧ Real.cos (6895/2048) ≤ (-9747703261/10000000000)) ∧ ((-174383/781250) ≤ Real.sin (6895/2048) ∧ Real.sin (6895/2048) ≤ (-2232102399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((-1914776321/2000000000) ≤ Real.cos (3517/1024) ∧ Real.cos (3517/1024) ≤ (-2393470401/2500000000)) ∧ ((-2888042767/10000000000) ≤ Real.sin (3517/1024) ∧ Real.sin (3517/1024) ≤ (-1444021383/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((-374719521/400000000) ≤ Real.cos (3583/1024) ∧ Real.cos (3583/1024) ≤ (-1170998503/1250000000)) ∧ ((-3498685521/10000000000) ≤ Real.sin (3583/1024) ∧ Real.sin (3583/1024) ≤ (-43733569/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((-9139117033/10000000000) ≤ Real.cos (3645/1024) ∧ Real.cos (3645/1024) ≤ (-1142389629/1250000000)) ∧ ((-63423913/156250000) ≤ Real.sin (3645/1024) ∧ Real.sin (3645/1024) ≤ (-4059130431/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((-4443984221/5000000000) ≤ Real.cos (7409/2048) ∧ Real.cos (7409/2048) ≤ (-8887968441/10000000000)) ∧ ((-4583013963/10000000000) ≤ Real.sin (7409/2048) ∧ Real.sin (7409/2048) ≤ (-2291506981/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((-4310849833/5000000000) ≤ Real.cos (3761/1024) ∧ Real.cos (3761/1024) ≤ (-1724339933/2000000000)) ∧ ((-5066191359/10000000000) ≤ Real.sin (3761/1024) ∧ Real.sin (3761/1024) ≤ (-2533095679/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((-8339982533/10000000000) ≤ Real.cos (7631/2048) ∧ Real.cos (7631/2048) ≤ (-2084995633/2500000000)) ∧ ((-1379417707/2500000000) ≤ Real.sin (7631/2048) ∧ Real.sin (7631/2048) ≤ (-5517670827/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((-322082167/400000000) ≤ Real.cos (3867/1024) ∧ Real.cos (3867/1024) ≤ (-4026027087/5000000000)) ∧ ((-592995983/1000000000) ≤ Real.sin (3867/1024) ∧ Real.sin (3867/1024) ≤ (-5929959829/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((-193902663/250000000) ≤ Real.cos (7833/2048) ∧ Real.cos (7833/2048) ≤ (-7756106519/10000000000)) ∧ ((-3156058129/5000000000) ≤ Real.sin (7833/2048) ∧ Real.sin (7833/2048) ≤ (-6312116257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((-7451814861/10000000000) ≤ Real.cos (7929/2048) ∧ Real.cos (7929/2048) ≤ (-372590743/500000000)) ∧ ((-1333723439/2000000000) ≤ Real.sin (7929/2048) ∧ Real.sin (7929/2048) ≤ (-3334308597/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((-1786207823/2500000000) ≤ Real.cos (8021/2048) ∧ Real.cos (8021/2048) ≤ (-7144831291/10000000000)) ∧ ((-6996526697/10000000000) ≤ Real.sin (8021/2048) ∧ Real.sin (8021/2048) ≤ (-874565837/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((-6837697003/10000000000) ≤ Real.cos (8109/2048) ∧ Real.cos (8109/2048) ≤ (-3418848501/5000000000)) ∧ ((-7296978807/10000000000) ≤ Real.sin (8109/2048) ∧ Real.sin (8109/2048) ≤ (-3648489403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((-3262671613/5000000000) ≤ Real.cos (8195/2048) ∧ Real.cos (8195/2048) ≤ (-261013729/400000000)) ∧ ((-947198961/1250000000) ≤ Real.sin (8195/2048) ∧ Real.sin (8195/2048) ≤ (-7577591687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt175 : ((-6216794841/10000000000) ≤ Real.cos (8277/2048) ∧ Real.cos (8277/2048) ≤ (-155419871/250000000)) ∧ ((-1958179351/2500000000) ≤ Real.sin (8277/2048) ∧ Real.sin (8277/2048) ≤ (-7832717403/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt176 : ((-5906164687/10000000000) ≤ Real.cos (8357/2048) ∧ Real.cos (8357/2048) ≤ (-2953082343/5000000000)) ∧ ((-8069524069/10000000000) ≤ Real.sin (8357/2048) ∧ Real.sin (8357/2048) ≤ (-2017381017/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt177 : ((-699833379/1250000000) ≤ Real.cos (4217/1024) ∧ Real.cos (4217/1024) ≤ (-5598667031/10000000000)) ∧ ((-1035728363/1250000000) ≤ Real.sin (4217/1024) ∧ Real.sin (4217/1024) ≤ (-8285826903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt178 : ((-5291545027/10000000000) ≤ Real.cos (8509/2048) ∧ Real.cos (8509/2048) ≤ (-2645772513/5000000000)) ∧ ((-8485254931/10000000000) ≤ Real.sin (8509/2048) ∧ Real.sin (8509/2048) ≤ (-848525493/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp179 : (2727747/16777216) ≤ (((33:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (133/256) 133 256 (2727747/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((33:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (172829/1048576) :=
  rpow_hi 33 (by norm_num) (33/64) 132 256 (172829/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (1439513/8388608) ≤ (((29:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (67/128) 134 256 (1439513/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((29:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1458575/8388608) :=
  rpow_hi 29 (by norm_num) (133/256) 133 256 (1458575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (135/256) 135 256 (5820275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 134 256 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (135/256) 135 256 (2349919/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 134 256 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (135/256) 135 256 (4038287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 134 256 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (135/256) 135 256 (1794991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 134 256 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (135/256) 135 256 (3260893/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 134 256 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (135/256) 135 256 (6012603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 134 256 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (135/256) 135 256 (5603777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 134 256 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (135/256) 135 256 (5266303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 134 256 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (135/256) 135 256 (4981681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 134 256 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (135/256) 135 256 (1184371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 134 256 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (135/256) 135 256 (4525017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 134 256 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (135/256) 135 256 (2168995/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 134 256 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (135/256) 135 256 (2085865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 134 256 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (135/256) 135 256 (2011339/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 134 256 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (135/256) 135 256 (1944037/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 134 256 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (135/256) 135 256 (1882869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 134 256 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (135/256) 135 256 (913481/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((18:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3695417/16777216) :=
  rpow_hi 18 (by norm_num) (67/128) 134 256 (3695417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (135/256) 135 256 (1775607/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((19:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (898075/4194304) :=
  rpow_hi 19 (by norm_num) (67/128) 134 256 (898075/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (135/256) 135 256 (864111/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((20:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1748567/8388608) :=
  rpow_hi 20 (by norm_num) (67/128) 134 256 (1748567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (135/256) 135 256 (3368647/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((21:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3408953/16777216) :=
  rpow_hi 21 (by norm_num) (67/128) 134 256 (3408953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (135/256) 135 256 (821753/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((22:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3326947/16777216) :=
  rpow_hi 22 (by norm_num) (67/128) 134 256 (3326947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (401357/2097152) ≤ (((23:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (135/256) 135 256 (401357/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((23:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1625215/8388608) :=
  rpow_hi 23 (by norm_num) (67/128) 134 256 (1625215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (784899/4194304) ≤ (((24:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (135/256) 135 256 (784899/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((24:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (794705/4194304) :=
  rpow_hi 24 (by norm_num) (67/128) 134 256 (794705/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 136 256 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((2:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (11640555/16777216) :=
  rpow_hi 2 (by norm_num) (135/256) 135 256 (11640555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 136 256 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((3:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (9399681/16777216) :=
  rpow_hi 3 (by norm_num) (135/256) 135 256 (9399681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 136 256 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((4:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (8076579/16777216) :=
  rpow_hi 4 (by norm_num) (135/256) 135 256 (8076579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 136 256 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((5:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (7179969/16777216) :=
  rpow_hi 5 (by norm_num) (135/256) 135 256 (7179969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 136 256 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((6:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (6521791/16777216) :=
  rpow_hi 6 (by norm_num) (135/256) 135 256 (6521791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 136 256 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((7:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (93947/262144) :=
  rpow_hi 7 (by norm_num) (135/256) 135 256 (93947/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 136 256 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((8:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2801891/8388608) :=
  rpow_hi 8 (by norm_num) (135/256) 135 256 (2801891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 136 256 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (((9:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (1316577/4194304) :=
  rpow_hi 9 (by norm_num) (135/256) 135 256 (1316577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 136 256 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((10:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2490843/8388608) :=
  rpow_hi 10 (by norm_num) (135/256) 135 256 (2490843/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 136 256 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (((11:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4737489/16777216) :=
  rpow_hi 11 (by norm_num) (135/256) 135 256 (4737489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 136 256 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((12:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2262511/8388608) :=
  rpow_hi 12 (by norm_num) (135/256) 135 256 (2262511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 136 256 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((13:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4337995/16777216) :=
  rpow_hi 13 (by norm_num) (135/256) 135 256 (4337995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 136 256 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((14:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4171735/16777216) :=
  rpow_hi 14 (by norm_num) (135/256) 135 256 (4171735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 136 256 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((15:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4022683/16777216) :=
  rpow_hi 15 (by norm_num) (135/256) 135 256 (4022683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 136 256 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((16:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3888079/16777216) :=
  rpow_hi 16 (by norm_num) (135/256) 135 256 (3888079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 136 256 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((17:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3765743/16777216) :=
  rpow_hi 17 (by norm_num) (135/256) 135 256 (3765743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 136 256 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((18:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3653929/16777216) :=
  rpow_hi 18 (by norm_num) (135/256) 135 256 (3653929/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (17/32) 136 256 (3510603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((19:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3551219/16777216) :=
  rpow_hi 19 (by norm_num) (135/256) 135 256 (3551219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 20 (by norm_num) (17/32) 136 256 (427029/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((20:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3456449/16777216) :=
  rpow_hi 20 (by norm_num) (135/256) 135 256 (3456449/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 21 (by norm_num) (17/32) 136 256 (1664411/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((21:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (842163/4194304) :=
  rpow_hi 21 (by norm_num) (135/256) 135 256 (842163/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (768183/4194304) ≤ (((25:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (135/256) 135 256 (768183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((25:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (48619/262144) :=
  rpow_hi 25 (by norm_num) (67/128) 134 256 (48619/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 22 (by norm_num) (17/32) 136 256 (1623781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((22:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3287017/16777216) :=
  rpow_hi 22 (by norm_num) (135/256) 135 256 (3287017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (189/160) ≤ t) (h4 : t ≤ (759/640)) : ZC σ t := by
  refine ⟨32, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (759/640) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (858359/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (861961/1048576) := imul_nn (858359/1048576) (861961/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (105/128) (1801/1048576) (by norm_num) hx2
  have hc2 : (1361471053/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3416244247/5000000000) := cos_encl2 _ (105/128) (isub (1361471053/2000000000) (3416244247/5000000000) (imul_nn (6819916849/10000000000) (681992691/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-785099/625000000) (785099/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (114091647/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7325303567/10000000000) := sin_encl2 _ (105/128) (iadd (114091647/156250000) (7325303567/10000000000) (imul_nn (7313579093/10000000000) (3656794941/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2342737/2000000000) (2342737/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2374399657/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4779257451/10000000000) := imul_nn (2374399657/5000000000) (4779257451/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2546884369/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5123976671/10000000000) := imul_nn (2546884369/5000000000) (5123976671/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7374399657/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14779257451/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2546884369/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5123976671/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1360737/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1366175/1048576) := imul_nn (1360737/1048576) (1366175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2663/2048) (2719/1048576) (by norm_num) hx3
  have hc3 : (1323584389/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2697152733/10000000000) := cos_encl2 _ (2663/2048) (isub (1323584389/5000000000) (2697152733/10000000000) (imul_nn (2672156263/10000000000) (20876291/78125000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4997497/2000000000) (4997497/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4814701849/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4821647081/5000000000) := sin_encl2 _ (2663/2048) (iadd (4814701849/5000000000) (4821647081/5000000000) (imul_nn (9636332731/10000000000) (9636365129/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6929033/10000000000) (6929033/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1495898389/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (306139951/2000000000) := imul_nn (1495898389/10000000000) (306139951/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (5441515327/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (85512561/156250000) := imul_nn (5441515327/10000000000) (85512561/156250000) hp3 hs3 (by norm_num)
  have hS3 : (16244697703/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8154978603/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2107056813/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (423871223/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1716719/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1723921/1048576) := imul_nn (1716719/1048576) (1723921/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (105/64) (3601/1048576) (by norm_num) hx4
  have hc4 : (-91497189/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-331728577/5000000000) := cos_encl2 _ (105/64) (isub (-91497189/1250000000) (-331728577/5000000000) (imul_py (-697719391/10000000000) (-27908611/400000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34258121/10000000000) (34258121/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4986587383/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4989012891/5000000000) := sin_encl2 _ (105/64) (iadd (4986587383/5000000000) (4989012891/5000000000) (imul_nn (9975570861/10000000000) (9975629687/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-479219/2000000000) (479219/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-89536621/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-322867067/10000000000) := imul_px (-89536621/2500000000) (-322867067/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4853380011/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2441055081/5000000000) := imul_nn (4853380011/10000000000) (2441055081/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (15886551219/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15987090139/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3847166019/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15478890737/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (996607/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1000705/524288) := imul_nn (996607/524288) (1000705/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3901/2048) (2049/524288) (by norm_num) hx5
  have hc5 : (-828765609/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-324119337/1000000000) := cos_encl2 _ (3901/2048) (isub (-828765609/2500000000) (-324119337/1000000000) (imul_py (-3278140421/10000000000) (-655623077/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-7384403/2000000000) (7384403/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4717269523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4730117087/5000000000) := sin_encl2 _ (3901/2048) (iadd (4717269523/5000000000) (4730117087/5000000000) (imul_nn (1889470107/2000000000) (1889484537/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12811489/10000000000) (12811489/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1445724239/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-351162417/2500000000) := imul_px (-1445724239/10000000000) (-351162417/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4088686057/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4125680921/10000000000) := imul_nn (4088686057/10000000000) (4125680921/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (722041349/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14582440471/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19477350133/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9802285829/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2219097/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2228135/1048576) := imul_nn (2219097/1048576) (2228135/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4343/2048) (4519/1048576) (by norm_num) hx6
  have hc6 : (-5261990241/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5188451399/10000000000) := cos_encl2 _ (4343/2048) (isub (-5261990241/10000000000) (-5188451399/10000000000) (imul_py (-5225245083/10000000000) (-5225196557/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18372579/5000000000) (18372579/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (340145779/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1068595207/1250000000) := sin_encl2 _ (4343/2048) (iadd (340145779/400000000) (1068595207/1250000000) (imul_nn (341046539/400000000) (266445083/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-22519/10000000) (22519/10000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1044445981/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-409066319/2000000000) := imul_px (-1044445981/5000000000) (-409066319/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (670441771/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (678733281/2000000000) := imul_nn (670441771/2000000000) (678733281/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (6175967509/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3134277219/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5707389747/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22998238063/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2410263/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2419945/1048576) := imul_nn (2410263/1048576) (2419945/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4717/2048) (4841/1048576) (by norm_num) hx7
  have hc7 : (-840135629/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6652357883/10000000000) := cos_encl2 _ (4717/2048) (isub (-840135629/1250000000) (-6652357883/10000000000) (imul_py (-6686757089/10000000000) (-3343342913/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-34327943/10000000000) (34327943/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3702295703/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7466412653/10000000000) := sin_encl2 _ (4717/2048) (iadd (3702295703/5000000000) (7466412653/10000000000) (imul_nn (929432801/1250000000) (7435541651/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15435501/5000000000) (15435501/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-616064121/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2420586489/10000000000) := imul_px (-616064121/2500000000) (-2420586489/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2694300913/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2737527603/10000000000) := imul_nn (2694300913/10000000000) (2737527603/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (4943839267/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10116522387/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25523859901/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12867882833/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2586325/1048576) := imul_nn (2575659/1048576) (2586325/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5041/2048) (5333/1048576) (by norm_num) hx8
  have hc8 : (-3903332233/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-309703623/400000000) := cos_encl2 _ (5041/2048) (isub (-3903332233/5000000000) (-309703623/400000000) (imul_py (-3887338899/5000000000) (-7774577243/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-7996667/2500000000) (7996667/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6249604779/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1582192323/2500000000) := sin_encl2 _ (5041/2048) (iadd (6249604779/10000000000) (1582192323/2500000000) (imul_nn (1572286591/2500000000) (6289227707/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7908317/2000000000) (7908317/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2671836881/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2628467437/10000000000) := imul_px (-2671836881/10000000000) (-2628467437/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2121626153/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (135376633/625000000) := imul_nn (2121626153/10000000000) (135376633/625000000) hp8 hs8 (by norm_num)
  have hS8 : (7215841653/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (149761099/200000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13822743027/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13950895897/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2721475/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2732349/1048576) := imul_nn (2721475/1048576) (2732349/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2663/1024) (5437/1048576) (by norm_num) hx9
  have hc9 : (-8598609943/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8545087983/10000000000) := cos_encl2 _ (2663/1024) (isub (-8598609943/10000000000) (-8545087983/10000000000) (imul_py (-8571906579/10000000000) (-8571791347/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6675841/2500000000) (6675841/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5105476343/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5194438429/10000000000) := sin_encl2 _ (2663/1024) (iadd (5105476343/10000000000) (5194438429/10000000000) (imul_nn (514992277/1000000000) (2574996001/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44446427/10000000000) (44446427/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2769473231/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1364355449/5000000000) := imul_px (-2769473231/10000000000) (-1364355449/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (3184251/19531250) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1673044629/10000000000) := imul_nn (3184251/19531250) (1673044629/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2223184211/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1189836013/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14637911283/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29574836423/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1425787/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1431685/524288) := imul_nn (1425787/524288) (1431685/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5581/2048) (2949/524288) (by norm_num) hx10
  have hc10 : (-458394037/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2280556299/2500000000) := cos_encl2 _ (5581/2048) (isub (-458394037/500000000) (-2280556299/2500000000) (imul_py (-4572562651/5000000000) (-4572490317/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11377719/5000000000) (11377719/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1997036261/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (819402999/2000000000) := sin_encl2 _ (5581/2048) (iadd (1997036261/5000000000) (819402999/2000000000) (imul_nn (4045511759/10000000000) (2022787879/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-51439237/10000000000) (51439237/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1398344469/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-689460371/2500000000) := imul_px (-1398344469/5000000000) (-689460371/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (603746271/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (624903227/5000000000) := imul_nn (603746271/5000000000) (624903227/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (412419871/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (250187821/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7620828777/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30824642877/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2969595/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2981893/1048576) := imul_nn (2969595/1048576) (2981893/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1453/512) (6149/1048576) (by norm_num) hx11
  have hc11 : (-1194987027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-952465813/1000000000) := cos_encl2 _ (1453/512) (isub (-1194987027/1250000000) (-952465813/1000000000) (imul_py (-954235921/1000000000) (-149096799/156250000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8768503/5000000000) (8768503/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1467269691/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3046506329/10000000000) := sin_encl2 _ (1453/512) (iadd (1467269691/5000000000) (3046506329/10000000000) (imul_nn (598099429/2000000000) (1495274283/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55957763/10000000000) (55957763/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1388210459/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2740394563/10000000000) := imul_px (-1388210459/5000000000) (-2740394563/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (211078331/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (221194449/2500000000) := imul_nn (211078331/2500000000) (221194449/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (-563370717/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-147778399/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1957976777/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31709420673/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3077457/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3090095/1048576) := imul_nn (3077457/1048576) (3090095/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6023/2048) (6319/1048576) (by norm_num) hx12
  have hc12 : (-9811335349/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2446783257/2500000000) := cos_encl2 _ (6023/2048) (isub (-9811335349/10000000000) (-2446783257/2500000000) (imul_py (-9799323157/10000000000) (-489957261/500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-375381/312500000) (375381/312500000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (241776959/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (513089641/2500000000) := sin_encl2 _ (6023/2048) (iadd (241776959/1250000000) (513089641/2500000000) (imul_nn (99663451/500000000) (15572697/78125000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-14763337/2500000000) (14763337/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1362214473/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1345726591/5000000000) := imul_px (-1362214473/5000000000) (-1345726591/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (531907649/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (113980511/2000000000) := imul_nn (531907649/10000000000) (113980511/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-192558519/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3430345177/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31859536081/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8069830807/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (24817/8192) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (24919/8192) := imul_nn (24817/8192) (24919/8192) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6217/2048) (51/8192) (by norm_num) hx13
  have hc13 : (-9950511017/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1987430239/2000000000) := cos_encl2 _ (6217/2048) (isub (-9950511017/10000000000) (-1987430239/2000000000) (imul_py (-4971963729/5000000000) (-4971867377/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-6583559/10000000000) (6583559/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (124446619/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1119406997/10000000000) := sin_encl2 _ (6217/2048) (iadd (124446619/1250000000) (1119406997/10000000000) (imul_nn (1057479727/10000000000) (528750111/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2476271/400000000) (2476271/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2651359209/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2621400003/10000000000) := imul_px (-2651359209/10000000000) (-2621400003/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (65657523/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (298271119/10000000000) := imul_nn (65657523/2500000000) (298271119/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-6502529589/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-302587259/500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32122166173/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (32577594347/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3268739/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3281789/1048576) := imul_nn (3268739/1048576) (3281789/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6397/2048) (6525/1048576) (by norm_num) hx14
  have hc14 : (-9999493287/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-999705249/1000000000) := cos_encl2 _ (6397/2048) (isub (-9999493287/10000000000) (-999705249/1000000000) (imul_py (-9998369679/10000000000) (-4999088049/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-140451/1250000000) (140451/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (118344559/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (121391133/5000000000) := sin_encl2 _ (6397/2048) (iadd (118344559/10000000000) (121391133/5000000000) (imul_nn (705319/39062500) (180565161/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-12443421/2000000000) (12443421/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-641129907/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-79299859/312500000) := imul_px (-641129907/2500000000) (-79299859/312500000) hp14 hc14 (by norm_num)
  have hi14 : (7509979/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (7783143/1250000000) := imul_nn (7509979/2500000000) (7783143/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-9067049217/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2147335167/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (32152206089/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32639859491/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (104811/32768) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (105237/32768) := imul_nn (104811/32768) (105237/32768) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1641/512) (213/32768) (by norm_num) hx15
  have hc15 : (-9983978683/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9975519961/10000000000) := cos_encl2 _ (1641/512) (isub (-9983978683/10000000000) (-9975519961/10000000000) (imul_py (-9979854743/10000000000) (-9979643901/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-206197/500000000) (206197/500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-136582/1953125) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-569543449/10000000000) := sin_encl2 _ (1641/512) (iadd (-136582/1953125) (-569543449/10000000000) (imul_py (-634428347/10000000000) (-317207471/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64871493/10000000000) (64871493/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1235526003/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-488595117/2000000000) := imul_px (-1235526003/5000000000) (-488595117/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-173077921/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-871747/62500000) := imul_px (-173077921/10000000000) (-871747/62500000) hp15 hs15 (by norm_num)
  have hS15 : (-11538101223/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-11032316253/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (3997391021/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32500379971/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (858553/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (862023/262144) := imul_nn (858553/262144) (862023/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6721/2048) (1735/262144) (by norm_num) hx16
  have hc16 : (-9911201849/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4946247281/5000000000) := cos_encl2 _ (6721/2048) (isub (-9911201849/10000000000) (-4946247281/5000000000) (imul_py (-2475489161/2500000000) (-9901739767/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1849041/2000000000) (1849041/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1462409259/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1331306467/10000000000) := sin_encl2 _ (6721/2048) (iadd (-1462409259/10000000000) (-1331306467/10000000000) (imul_py (-1396873161/10000000000) (-279368513/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-32768049/5000000000) (32768049/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-296593933/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-585689667/2500000000) := imul_px (-296593933/1250000000) (-585689667/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (-175051107/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-157641217/5000000000) := imul_px (-175051107/5000000000) (-157641217/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-13910852687/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-13375074921/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15814512977/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (32185097537/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (438663/131072) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (440441/131072) := imul_nn (438663/131072) (440441/131072) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1717/512) (889/131072) (by norm_num) hx17
  have hc17 : (-9790548837/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-488089559/500000000) := cos_encl2 _ (1717/512) (isub (-9790548837/10000000000) (-488089559/500000000) (imul_py (-9776282443/10000000000) (-4888028787/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-7133197/5000000000) (7133197/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1084855167/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2037046059/10000000000) := sin_encl2 _ (1717/512) (iadd (-1084855167/5000000000) (-2037046059/10000000000) (imul_py (-525850597/2500000000) (-420670801/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33153973/5000000000) (33153973/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1135865863/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-448025361/2000000000) := imul_px (-1135865863/5000000000) (-448025361/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (-31465293/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-116864861/2500000000) := imul_px (-31465293/625000000) (-116864861/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-16182584413/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-7807600863/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (15562790633/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (31717638093/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (1789917/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1797155/524288) := imul_nn (1789917/524288) (1797155/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3503/1024) (3619/524288) (by norm_num) hx18
  have hc18 : (-4815750251/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9593211639/10000000000) := cos_encl2 _ (3503/1024) (isub (-4815750251/5000000000) (-9593211639/10000000000) (imul_py (-9612470573/10000000000) (-300382549/312500000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-19029929/10000000000) (19029929/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2823235969/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2690466389/10000000000) := sin_encl2 _ (3503/1024) (iadd (-2823235969/10000000000) (-2690466389/10000000000) (imul_py (-2756884019/10000000000) (-2756818339/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-1327039/200000000) (1327039/200000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-433984647/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-534257301/2500000000) := imul_px (-433984647/2000000000) (-534257301/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (-318029643/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-599341019/10000000000) := imul_px (-318029643/5000000000) (-599341019/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-71689483/39062500) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-1775223093/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1524476099/500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (15559148537/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3646743/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3661545/1048576) := imul_nn (3646743/1048576) (3661545/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7137/2048) (7401/1048576) (by norm_num) hx19
  have hc19 : (-4720172317/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-293518721/312500000) := cos_encl2 _ (7137/2048) (isub (-4720172317/5000000000) (-293518721/312500000) (imul_py (-9416589131/10000000000) (-376654183/400000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-23755503/10000000000) (23755503/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-429018833/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-65982791/200000000) := sin_encl2 _ (7137/2048) (iadd (-429018833/1250000000) (-65982791/200000000) (imul_py (-134627481/400000000) (-3365603189/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-66463639/10000000000) (66463639/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2068382309/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2034384341/10000000000) := imul_px (-2068382309/10000000000) (-2034384341/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-751985229/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-89321893/1250000000) := imul_px (-751985229/10000000000) (-89321893/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-20420889957/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19786615271/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (29737536751/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3040372193/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3710605/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3725683/1048576) := imul_nn (3710605/1048576) (3725683/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3631/1024) (7539/1048576) (by norm_num) hx20
  have hc20 : (-1844408037/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9165236387/10000000000) := cos_encl2 _ (3631/1024) (isub (-1844408037/2000000000) (-9165236387/10000000000) (imul_py (-9193757099/10000000000) (-9193519473/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-14141543/5000000000) (14141543/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3999906921/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3867603601/10000000000) := sin_encl2 _ (3631/1024) (iadd (-3999906921/10000000000) (-3867603601/10000000000) (imul_py (-3933806099/10000000000) (-3933704423/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-33050411/5000000000) (33050411/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-393562497/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-386587283/2000000000) := imul_px (-393562497/2000000000) (-386587283/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-26672063/312500000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-815672561/10000000000) := imul_px (-26672063/312500000) (-815672561/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-11194351221/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-10859775843/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (5776806147/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (29588049369/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (1885519/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1893041/524288) := imul_nn (1885519/524288) (1893041/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1845/512) (3761/524288) (by norm_num) hx21
  have hc21 : (-4491970877/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-35679083/40000000) := cos_encl2 _ (1845/512) (isub (-4491970877/5000000000) (-35679083/40000000) (imul_py (-8951971419/10000000000) (-1790348217/2000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-6394067/2000000000) (6394067/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-904184199/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4392371703/10000000000) := sin_encl2 _ (1845/512) (iadd (-904184199/2000000000) (-4392371703/10000000000) (imul_py (-891340737/2000000000) (-4456589013/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-6421731/1000000000) (6421731/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-934690611/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1834083711/10000000000) := imul_px (-934690611/5000000000) (-1834083711/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2939733/31250000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-903159691/10000000000) := imul_px (-2939733/31250000) (-903159691/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1516130229/625000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-23553635397/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (1117732647/400000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (14342444839/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3828659/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3844173/1048576) := imul_nn (3828659/1048576) (3844173/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7493/2048) (7757/1048576) (by norm_num) hx22
  have hc22 : (-8729142029/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-865576207/1000000000) := cos_encl2 _ (7493/2048) (isub (-8729142029/10000000000) (-865576207/1000000000) (imul_py (-271642843/312500000) (-8692333123/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-36571053/10000000000) (36571053/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1001581507/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2439581519/5000000000) := sin_encl2 _ (7493/2048) (iadd (-1001581507/2000000000) (-2439581519/5000000000) (imul_py (-2471801461/5000000000) (-4943467651/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-64304613/10000000000) (64304613/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-443327993/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-434324627/2500000000) := imul_px (-443327993/2500000000) (-434324627/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-40693953/400000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-979297097/10000000000) := imul_px (-40693953/400000000) (-979297097/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-6507848909/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-5058186781/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (538519347/200000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (27705592581/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3883269/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3899131/1048576) := imul_nn (3883269/1048576) (3899131/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (475/128) (7931/1048576) (by norm_num) hx23
  have hc23 : (-4231658599/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-838152861/1000000000) := cos_encl2 _ (475/128) (isub (-4231658599/5000000000) (-838152861/1000000000) (imul_py (-2105635841/2500000000) (-2105575611/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-20386917/5000000000) (20386917/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-272725413/500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-665868089/1250000000) := sin_encl2 _ (475/128) (iadd (-272725413/500000000) (-665868089/1250000000) (imul_py (-2695401793/5000000000) (-2695324693/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-31852337/5000000000) (31852337/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-840175577/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1643852033/10000000000) := imul_px (-840175577/5000000000) (-1643852033/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-1082966529/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-8162209/78125000) := imul_px (-1082966529/10000000000) (-8162209/78125000) hp23 hs23 (by norm_num)
  have hS23 : (-2771174679/1000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-13467392969/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (25843000821/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (26660829829/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (1968217/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1976231/524288) := imul_nn (1968217/524288) (1976231/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (963/256) (4007/524288) (by norm_num) hx24
  have hc24 : (-8182466723/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8093399273/10000000000) := cos_encl2 _ (963/256) (isub (-8182466723/10000000000) (-8093399273/10000000000) (imul_py (-4069025919/5000000000) (-4068907079/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-8882977/2000000000) (8882977/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2936787447/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5749011041/10000000000) := sin_encl2 _ (963/256) (iadd (-2936787447/5000000000) (-5749011041/10000000000) (imul_py (-5811377831/10000000000) (-726401013/1250000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-62197063/10000000000) (62197063/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1589326521/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1552629459/10000000000) := imul_px (-1589326521/10000000000) (-1552629459/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1140857479/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-275721103/2500000000) := imul_px (-1140857479/10000000000) (-275721103/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (-29301073311/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-28487415397/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (12351071671/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (25557945417/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (3986997/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4003275/1048576) := imul_nn (3986997/1048576) (4003275/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7803/2048) (8139/1048576) (by norm_num) hx25
  have hc25 : (-1579168199/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7799390057/10000000000) := cos_encl2 _ (7803/2048) (isub (-1579168199/2000000000) (-7799390057/10000000000) (imul_py (-7847733729/10000000000) (-7847497323/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-24053633/5000000000) (24053633/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-3129371017/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6136727811/10000000000) := sin_encl2 _ (7803/2048) (iadd (-3129371017/5000000000) (-6136727811/10000000000) (imul_py (-247913131/400000000) (-619764157/1000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-60913759/10000000000) (60913759/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-300341933/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1464828579/10000000000) := imul_px (-300341933/2000000000) (-1464828579/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1190349883/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-9220469/80000000) := imul_px (-1190349883/10000000000) (-9220469/80000000) hp25 hs25 (by norm_num)
  have hS25 : (-120323371/39062500) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-3744030497/1250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (23511793459/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (3050673349/1250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (48859/262144) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (4035577/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4051975/1048576) := imul_nn (4035577/1048576) (4051975/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3949/1024) (8199/1048576) (by norm_num) hx26
  have hc26 : (-3801576751/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1500082457/2000000000) := cos_encl2 _ (3949/1024) (isub (-3801576751/5000000000) (-1500082457/2000000000) (imul_py (-1887974581/2500000000) (-7551667463/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-25627589/5000000000) (25627589/5000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1322822231/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-259832461/400000000) := sin_encl2 _ (3949/1024) (iadd (-1322822231/2000000000) (-259832461/400000000) (imul_py (-3277530767/5000000000) (-3277430573/5000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-59049621/10000000000) (59049621/10000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-141709319/1000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-345065823/2500000000) := imul_px (-141709319/1000000000) (-345065823/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (-154094151/1250000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-37355989/312500000) := imul_px (-154094151/1250000000) (-37355989/312500000) hp26 hs26 (by norm_num)
  have hS26 : (-16109938083/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-7833126817/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (22279040251/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2901249393/1250000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1533357/8388608) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (1020553/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1024631/262144) := imul_nn (1020553/262144) (1024631/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7989/2048) (2039/262144) (by norm_num) hx27
  have hc27 : (-913352579/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1439902159/2000000000) := cos_encl2 _ (7989/2048) (isub (-913352579/1250000000) (-1439902159/2000000000) (imul_py (-362663771/500000000) (-7253056007/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-13386303/2500000000) (13386303/2500000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-867557049/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6827413763/10000000000) := sin_encl2 _ (7989/2048) (iadd (-867557049/1250000000) (-6827413763/10000000000) (imul_py (-6884039199/10000000000) (-1720957739/2500000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-56417193/10000000000) (56417193/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-83476041/625000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-259833037/2000000000) := imul_px (-83476041/625000000) (-259833037/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1268648791/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-61600979/500000000) := imul_px (-1268648791/10000000000) (-61600979/500000000) hp27 hs27 (by norm_num)
  have hS27 : (-16777746411/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-32631672453/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1050519573/500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (5494493891/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3009743/16777216) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (4127099/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4143749/1048576) := imul_nn (4127099/1048576) (4143749/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8077/2048) (8325/1048576) (by norm_num) hx28
  have hc28 : (-7007950913/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-861697001/1250000000) := cos_encl2 _ (8077/2048) (isub (-7007950913/10000000000) (-861697001/1250000000) (imul_py (-1390174599/2000000000) (-3475326963/5000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-28538959/5000000000) (28538959/5000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-7244438747/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1426768299/2000000000) := sin_encl2 _ (8077/2048) (iadd (-7244438747/10000000000) (-1426768299/2000000000) (imul_py (-1797313353/2500000000) (-718902683/1000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-11037067/2000000000) (11037067/2000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1257188989/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-610338029/5000000000) := imul_px (-1257188989/10000000000) (-610338029/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (-324903411/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1263220933/10000000000) := imul_px (-324903411/2500000000) (-1263220933/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-34812681811/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-33852348511/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2463847227/1250000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (20714754631/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1477887/8388608) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (2085251/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (2093693/524288) := imul_nn (2085251/524288) (2093693/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4081/1024) (4221/524288) (by norm_num) hx29
  have hc29 : (-3353371447/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3293111563/5000000000) := cos_encl2 _ (4081/1024) (isub (-3353371447/5000000000) (-3293111563/5000000000) (imul_py (-3323295357/5000000000) (-3323187653/5000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-3007609/500000000) (3007609/500000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1504995803/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7417714551/10000000000) := sin_encl2 _ (4081/1024) (iadd (-1504995803/2000000000) (-7417714551/10000000000) (imul_py (-3735733927/5000000000) (-466951607/625000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-53511161/10000000000) (53511161/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-590789803/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-286295531/2500000000) := imul_px (-590789803/5000000000) (-286295531/2500000000) hp29 hc29 (by norm_num)
  have hi29 : (-265146939/2000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1289758021/10000000000) := imul_px (-265146939/2000000000) (-1289758021/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-35994261417/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-6999506127/2000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (18385043121/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (1942499661/1000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (358277/2097152) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2904555/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (2106413/524288) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (2115027/524288) := imul_nn (2106413/524288) (2115027/524288) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8245/2048) (4307/524288) (by norm_num) hx30
  have hc30 : (-1280391357/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-784332967/1250000000) := cos_encl2 _ (8245/2048) (isub (-1280391357/2000000000) (-784332967/1250000000) (imul_py (-6338417199/10000000000) (-3169101661/5000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-31769793/5000000000) (31769793/5000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3893348799/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7682297041/10000000000) := sin_encl2 _ (8245/2048) (iadd (-3893348799/5000000000) (-7682297041/10000000000) (imul_py (-3867313907/5000000000) (-309374673/400000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-6508723/1250000000) (6508723/1250000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-110833857/1000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1071962213/10000000000) := imul_px (-110833857/1000000000) (-1071962213/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1348071781/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-656220993/5000000000) := imul_px (-1348071781/10000000000) (-656220993/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-37102599987/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-2254343303/625000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (851848567/500000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (141504333/78125000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1408901/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (713965/4194304) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (16615/4096) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (16681/4096) := imul_nn (16615/4096) (16681/4096) hT hL31 (by norm_num)
  have hd31 := dtrig _ (2081/512) (33/4096) (by norm_num) hx31
  have hc31 : (-6099656973/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-298549243/500000000) := cos_encl2 _ (2081/512) (isub (-6099656973/10000000000) (-298549243/500000000) (imul_py (-754427357/1250000000) (-6035222977/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-64238117/10000000000) (64238117/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-8021938141/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3962214483/5000000000) := sin_encl2 _ (2081/512) (iadd (-8021938141/10000000000) (-3962214483/5000000000) (imul_py (-398665647/500000000) (-7973054167/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-48625201/10000000000) (48625201/10000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1038298987/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-62678207/625000000) := imul_px (-1038298987/10000000000) (-62678207/625000000) hp31 hc31 (by norm_num)
  have hi31 : (-1365514533/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-665470117/5000000000) := imul_px (-1365514533/10000000000) (-665470117/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-19070449487/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-231702151/62500000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (15671456807/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (1678161439/1000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2771705/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2809489/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (4292765/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4309859/1048576) := imul_nn (4292765/1048576) (4309859/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8401/2048) (8547/1048576) (by norm_num) hx32
  have hc32 : (-1449560119/2500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-5664461757/10000000000) := cos_encl2 _ (8401/2048) (isub (-1449560119/2500000000) (-5664461757/10000000000) (imul_py (-1432861579/2500000000) (-5731255917/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-834927/125000000) (834927/125000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-1030157451/1250000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8147552723/10000000000) := sin_encl2 _ (8401/2048) (iadd (-1030157451/1250000000) (-8147552723/10000000000) (imul_py (-8194542277/10000000000) (-4097135027/5000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-46717331/10000000000) (46717331/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-970965197/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-187161171/2000000000) := imul_px (-970965197/10000000000) (-187161171/2000000000) hp32 hc32 (by norm_num)
  have hi32 : (-690034873/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1346028603/10000000000) := imul_px (-690034873/5000000000) (-1346028603/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-39111864171/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-7601630003/2000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (14291387061/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (15435585787/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have e1 := imul_nx (18261728327/10000000000) (2368101151/1250000000) hM hS32 (by norm_num)
  have e2 := imul_nn (3376340193/2000000000) (915282001/500000000) hT hI32 (by norm_num)
  have e3 := icmul (-970965197/312500000) (-187161171/62500000) (((32:ℕ)):ℝ) (by positivity) hr32 (by norm_num)
  have hPR : (1018135747/2500000000) ≤ PRe 32 σ t ∧ PRe 32 σ t ≤ (1826165467/2500000000) := iadd (1018135747/2500000000) (1826165467/2500000000) (iadd (8785857323/2500000000) (9312612307/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2899014151/625000000) (-8979425441/2000000000) hT hS32 (by norm_num)
  have f2 := imul_py (-3738305933/5000000000) (-1716641219/2500000000) hM hI32 (by norm_num)
  have f3 := icmul (-690034873/156250000) (-1346028603/312500000) (((32:ℕ)):ℝ) (by positivity) hi32 (by norm_num)
  have hPI : (888813439/2500000000) ≤ PIm 32 σ t ∧ PIm 32 σ t ≤ (6741716533/10000000000) := isub (888813439/2500000000) (6741716533/10000000000) (isub (-1975883077/500000000) (-37420515339/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1018135747/2500000000)^2 ≤ PRe 32 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (888813439/2500000000)^2 ≤ PIm 32 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 32 σ t (33/64) (133/256) (759/640) (2809489/16777216) (1018135747/2500000000) (888813439/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp32.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (189/160) ≤ t) (h4 : t ≤ (759/640)) : ZC σ t := by
  refine ⟨28, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (759/640) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp93 rp94 h1 h2
  have hx2 : (858359/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (861961/1048576) := imul_nn (858359/1048576) (861961/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (105/128) (1801/1048576) (by norm_num) hx2
  have hc2 : (1361471053/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3416244247/5000000000) := cos_encl2 _ (105/128) (isub (1361471053/2000000000) (3416244247/5000000000) (imul_nn (6819916849/10000000000) (681992691/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-785099/625000000) (785099/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (114091647/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7325303567/10000000000) := sin_encl2 _ (105/128) (iadd (114091647/156250000) (7325303567/10000000000) (imul_nn (7313579093/10000000000) (3656794941/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2342737/2000000000) (2342737/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4735958949/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (595791781/1250000000) := imul_nn (4735958949/10000000000) (595791781/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (1015999121/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2555060671/5000000000) := imul_nn (1015999121/2000000000) (2555060671/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14735958949/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1845791781/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1015999121/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2555060671/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp95 rp96 h1 h2
  have hx3 : (1360737/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1366175/1048576) := imul_nn (1360737/1048576) (1366175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2663/2048) (2719/1048576) (by norm_num) hx3
  have hc3 : (1323584389/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2697152733/10000000000) := cos_encl2 _ (2663/2048) (isub (1323584389/5000000000) (2697152733/10000000000) (imul_nn (2672156263/10000000000) (20876291/78125000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4997497/2000000000) (4997497/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4814701849/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4821647081/5000000000) := sin_encl2 _ (2663/2048) (iadd (4814701849/5000000000) (4821647081/5000000000) (imul_nn (9636332731/10000000000) (9636365129/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6929033/10000000000) (6929033/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (372373173/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1524144811/10000000000) := imul_nn (372373173/2500000000) (1524144811/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5418213813/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1089873523/2000000000) := imul_nn (5418213813/10000000000) (1089873523/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (16225451641/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16290479059/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5249104709/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10559488957/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp97 rp98 h1 h2
  have hx4 : (1716719/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1723921/1048576) := imul_nn (1716719/1048576) (1723921/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (105/64) (3601/1048576) (by norm_num) hx4
  have hc4 : (-91497189/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-331728577/5000000000) := cos_encl2 _ (105/64) (isub (-91497189/1250000000) (-331728577/5000000000) (imul_py (-697719391/10000000000) (-27908611/400000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34258121/10000000000) (34258121/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4986587383/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4989012891/5000000000) := sin_encl2 _ (105/64) (iadd (4986587383/5000000000) (4989012891/5000000000) (imul_nn (9975570861/10000000000) (9975629687/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-479219/2000000000) (479219/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-89053067/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-80280851/2500000000) := imul_px (-89053067/2500000000) (-80280851/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1206792259/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4855743701/10000000000) := imul_nn (1206792259/2500000000) (4855743701/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15869239373/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3193871131/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7662689227/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7707616329/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp99 rp100 h1 h2
  have hx5 : (996607/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1000705/524288) := imul_nn (996607/524288) (1000705/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3901/2048) (2049/524288) (by norm_num) hx5
  have hc5 : (-828765609/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-324119337/1000000000) := cos_encl2 _ (3901/2048) (isub (-828765609/2500000000) (-324119337/1000000000) (imul_py (-3278140421/10000000000) (-655623077/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-7384403/2000000000) (7384403/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4717269523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4730117087/5000000000) := sin_encl2 _ (3901/2048) (iadd (4717269523/5000000000) (4730117087/5000000000) (imul_nn (1889470107/2000000000) (1889484537/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12811489/10000000000) (12811489/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-718331803/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1395846571/10000000000) := imul_px (-718331803/5000000000) (-1395846571/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4063061803/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1024956121/2500000000) := imul_nn (4063061803/10000000000) (1024956121/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (14432575767/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3643377271/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19388440257/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9757528571/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp101 rp102 h1 h2
  have hx6 : (2219097/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2228135/1048576) := imul_nn (2219097/1048576) (2228135/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4343/2048) (4519/1048576) (by norm_num) hx6
  have hc6 : (-5261990241/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5188451399/10000000000) := cos_encl2 _ (4343/2048) (isub (-5261990241/10000000000) (-5188451399/10000000000) (imul_py (-5225245083/10000000000) (-5225196557/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18372579/5000000000) (18372579/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (340145779/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1068595207/1250000000) := sin_encl2 _ (4343/2048) (iadd (340145779/400000000) (1068595207/1250000000) (imul_nn (341046539/400000000) (266445083/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-22519/10000000) (22519/10000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-5185807/25000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1015532967/5000000000) := imul_px (-5185807/25000000) (-1015532967/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1664414031/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3369996979/10000000000) := imul_nn (1664414031/5000000000) (3369996979/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12358252967/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (250848863/200000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22717268319/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22885054121/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp103 rp104 h1 h2
  have hx7 : (2410263/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2419945/1048576) := imul_nn (2410263/1048576) (2419945/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4717/2048) (4841/1048576) (by norm_num) hx7
  have hc7 : (-840135629/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6652357883/10000000000) := cos_encl2 _ (4717/2048) (isub (-840135629/1250000000) (-6652357883/10000000000) (imul_py (-6686757089/10000000000) (-3343342913/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-34327943/10000000000) (34327943/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3702295703/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7466412653/10000000000) := sin_encl2 _ (4717/2048) (iadd (3702295703/5000000000) (7466412653/10000000000) (imul_nn (929432801/1250000000) (7435541651/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15435501/5000000000) (15435501/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2445596169/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2402256559/10000000000) := imul_px (-2445596169/10000000000) (-2402256559/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (668474569/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2716797971/10000000000) := imul_nn (668474569/2500000000) (2716797971/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (4956328399/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10140186591/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5078233319/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6400463023/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp105 rp106 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2586325/1048576) := imul_nn (2575659/1048576) (2586325/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5041/2048) (5333/1048576) (by norm_num) hx8
  have hc8 : (-3903332233/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-309703623/400000000) := cos_encl2 _ (5041/2048) (isub (-3903332233/5000000000) (-309703623/400000000) (imul_py (-3887338899/5000000000) (-7774577243/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-7996667/2500000000) (7996667/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6249604779/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1582192323/2500000000) := sin_encl2 _ (5041/2048) (iadd (6249604779/10000000000) (1582192323/2500000000) (imul_nn (1572286591/2500000000) (6289227707/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7908317/2000000000) (7908317/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-106008867/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2607203623/10000000000) := imul_px (-106008867/400000000) (-2607203623/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2104462591/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (107425147/500000000) := imul_nn (2104462591/10000000000) (107425147/500000000) hp8 hs8 (by norm_num)
  have hS8 : (7262435123/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (941622871/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13747814593/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3468794379/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp107 rp108 h1 h2
  have hx9 : (2721475/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2732349/1048576) := imul_nn (2721475/1048576) (2732349/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2663/1024) (5437/1048576) (by norm_num) hx9
  have hc9 : (-8598609943/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8545087983/10000000000) := cos_encl2 _ (2663/1024) (isub (-8598609943/10000000000) (-8545087983/10000000000) (imul_py (-8571906579/10000000000) (-8571791347/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6675841/2500000000) (6675841/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5105476343/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5194438429/10000000000) := sin_encl2 _ (2663/1024) (iadd (5105476343/10000000000) (5194438429/10000000000) (imul_nn (514992277/1000000000) (2574996001/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44446427/10000000000) (44446427/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2745804679/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-541078171/2000000000) := imul_px (-2745804679/10000000000) (-541078171/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (1616403369/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1658746407/10000000000) := imul_nn (1616403369/10000000000) (1658746407/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1129157611/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4827592113/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5822406511/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29409101439/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp109 rp110 h1 h2
  have hx10 : (1425787/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1431685/524288) := imul_nn (1425787/524288) (1431685/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5581/2048) (2949/524288) (by norm_num) hx10
  have hc10 : (-458394037/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2280556299/2500000000) := cos_encl2 _ (5581/2048) (isub (-458394037/500000000) (-2280556299/2500000000) (imul_py (-4572562651/5000000000) (-4572490317/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11377719/5000000000) (11377719/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1997036261/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (819402999/2000000000) := sin_encl2 _ (5581/2048) (iadd (1997036261/5000000000) (819402999/2000000000) (imul_nn (4045511759/10000000000) (2022787879/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-51439237/10000000000) (51439237/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2771646853/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1366573789/5000000000) := imul_px (-2771646853/10000000000) (-1366573789/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1196680569/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1238615449/10000000000) := imul_nn (1196680569/10000000000) (1238615449/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1744983591/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (418888907/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7577178281/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3830964611/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp111 rp112 h1 h2
  have hx11 : (2969595/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2981893/1048576) := imul_nn (2969595/1048576) (2981893/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1453/512) (6149/1048576) (by norm_num) hx11
  have hc11 : (-1194987027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-952465813/1000000000) := cos_encl2 _ (1453/512) (isub (-1194987027/1250000000) (-952465813/1000000000) (imul_py (-954235921/1000000000) (-149096799/156250000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8768503/5000000000) (8768503/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1467269691/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3046506329/10000000000) := sin_encl2 _ (1453/512) (iadd (1467269691/5000000000) (3046506329/10000000000) (imul_nn (598099429/2000000000) (1495274283/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55957763/10000000000) (55957763/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2750535967/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-339355717/1250000000) := imul_px (-2750535967/10000000000) (-339355717/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (836441751/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (219132223/2500000000) := imul_nn (836441751/10000000000) (219132223/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (-125694047/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-620401201/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (249161239/80000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1576212289/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp113 rp114 h1 h2
  have hx12 : (3077457/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3090095/1048576) := imul_nn (3077457/1048576) (3090095/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6023/2048) (6319/1048576) (by norm_num) hx12
  have hc12 : (-9811335349/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2446783257/2500000000) := cos_encl2 _ (6023/2048) (isub (-9811335349/10000000000) (-2446783257/2500000000) (imul_py (-9799323157/10000000000) (-489957261/500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-375381/312500000) (375381/312500000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (241776959/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (513089641/2500000000) := sin_encl2 _ (6023/2048) (iadd (241776959/1250000000) (513089641/2500000000) (imul_nn (99663451/500000000) (15572697/78125000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-14763337/2500000000) (14763337/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-674527931/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-33318183/125000000) := imul_px (-674527931/2500000000) (-33318183/125000000) hp12 hc12 (by norm_num)
  have hi12 : (263384799/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (35274841/625000000) := imul_nn (263384799/5000000000) (35274841/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-37036641/100000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3285855841/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31671924473/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8022160809/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp115 rp116 h1 h2
  have hx13 : (24817/8192) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (24919/8192) := imul_nn (24817/8192) (24919/8192) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6217/2048) (51/8192) (by norm_num) hx13
  have hc13 : (-9950511017/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1987430239/2000000000) := cos_encl2 _ (6217/2048) (isub (-9950511017/10000000000) (-1987430239/2000000000) (imul_py (-4971963729/5000000000) (-4971867377/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-6583559/10000000000) (6583559/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (124446619/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1119406997/10000000000) := sin_encl2 _ (6217/2048) (iadd (124446619/1250000000) (1119406997/10000000000) (imul_nn (1057479727/10000000000) (528750111/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2476271/400000000) (2476271/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2624927263/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1297633263/5000000000) := imul_px (-2624927263/10000000000) (-1297633263/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (260011859/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (295297593/10000000000) := imul_nn (260011859/10000000000) (295297593/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-6328591363/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5881122367/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7982984083/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (32383940829/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp117 rp118 h1 h2
  have hx14 : (3268739/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3281789/1048576) := imul_nn (3268739/1048576) (3281789/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6397/2048) (6525/1048576) (by norm_num) hx14
  have hc14 : (-9999493287/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-999705249/1000000000) := cos_encl2 _ (6397/2048) (isub (-9999493287/10000000000) (-999705249/1000000000) (imul_py (-9998369679/10000000000) (-4999088049/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-140451/1250000000) (140451/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (118344559/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (121391133/5000000000) := sin_encl2 _ (6397/2048) (iadd (118344559/10000000000) (121391133/5000000000) (imul_nn (705319/39062500) (180565161/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-12443421/2000000000) (12443421/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2538218027/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2511570237/10000000000) := imul_px (-2538218027/10000000000) (-2511570237/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (2973183/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (15406639/2500000000) := imul_nn (2973183/1000000000) (15406639/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-886680939/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2098173151/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (15980834081/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6489113477/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp119 rp120 h1 h2
  have hx15 : (104811/32768) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (105237/32768) := imul_nn (104811/32768) (105237/32768) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1641/512) (213/32768) (by norm_num) hx15
  have hc15 : (-9983978683/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9975519961/10000000000) := cos_encl2 _ (1641/512) (isub (-9983978683/10000000000) (-9975519961/10000000000) (imul_py (-9979854743/10000000000) (-9979643901/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-206197/500000000) (206197/500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-136582/1953125) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-569543449/10000000000) := sin_encl2 _ (1641/512) (iadd (-136582/1953125) (-569543449/10000000000) (imul_py (-634428347/10000000000) (-317207471/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64871493/10000000000) (64871493/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1222525039/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2417269197/10000000000) := imul_px (-1222525039/5000000000) (-2417269197/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-171256689/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-138011837/10000000000) := imul_px (-171256689/10000000000) (-138011837/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2827964867/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10809961801/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (31790411473/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (8076888887/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp121 rp122 h1 h2
  have hx16 : (858553/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (862023/262144) := imul_nn (858553/262144) (862023/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6721/2048) (1735/262144) (by norm_num) hx16
  have hc16 : (-9911201849/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4946247281/5000000000) := cos_encl2 _ (6721/2048) (isub (-9911201849/10000000000) (-4946247281/5000000000) (imul_py (-2475489161/2500000000) (-9901739767/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1849041/2000000000) (1849041/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1462409259/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1331306467/10000000000) := sin_encl2 _ (6721/2048) (iadd (-1462409259/10000000000) (-1331306467/10000000000) (imul_py (-1396873161/10000000000) (-279368513/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-32768049/5000000000) (32768049/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-586797979/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-579380681/2500000000) := imul_px (-586797979/2500000000) (-579380681/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (-173165437/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-62377249/2000000000) := imul_px (-173165437/5000000000) (-62377249/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1707381423/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-525099381/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31444080599/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (31995669303/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp123 rp124 h1 h2
  have hx17 : (438663/131072) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (440441/131072) := imul_nn (438663/131072) (440441/131072) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1717/512) (889/131072) (by norm_num) hx17
  have hc17 : (-9790548837/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-488089559/500000000) := cos_encl2 _ (1717/512) (isub (-9790548837/10000000000) (-488089559/500000000) (imul_py (-9776282443/10000000000) (-4888028787/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-7133197/5000000000) (7133197/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1084855167/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2037046059/10000000000) := sin_encl2 _ (1717/512) (iadd (-1084855167/5000000000) (-2037046059/10000000000) (imul_py (-525850597/2500000000) (-420670801/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33153973/5000000000) (33153973/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-561682251/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-138466937/625000000) := imul_px (-561682251/2500000000) (-138466937/625000000) hp17 hc17 (by norm_num)
  have hi17 : (-248951883/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-462314381/10000000000) := imul_px (-248951883/5000000000) (-462314381/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3976445097/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-15342955517/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (30946176833/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (15766677461/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp125 rp126 h1 h2
  have hx18 : (1789917/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1797155/524288) := imul_nn (1789917/524288) (1797155/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3503/1024) (3619/524288) (by norm_num) hx18
  have hc18 : (-4815750251/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9593211639/10000000000) := cos_encl2 _ (3503/1024) (isub (-4815750251/5000000000) (-9593211639/10000000000) (imul_py (-9612470573/10000000000) (-300382549/312500000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-19029929/10000000000) (19029929/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2823235969/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2690466389/10000000000) := sin_encl2 _ (3503/1024) (iadd (-2823235969/10000000000) (-2690466389/10000000000) (imul_py (-2756884019/10000000000) (-2756818339/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-1327039/200000000) (1327039/200000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-536390371/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1056518239/5000000000) := imul_px (-536390371/2500000000) (-1056518239/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-314459121/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-296306067/5000000000) := imul_px (-314459121/5000000000) (-296306067/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-1128208867/625000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-3491198399/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (30317258591/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (7735185697/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp127 rp128 h1 h2
  have hx19 : (3646743/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3661545/1048576) := imul_nn (3646743/1048576) (3661545/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7137/2048) (7401/1048576) (by norm_num) hx19
  have hc19 : (-4720172317/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-293518721/312500000) := cos_encl2 _ (7137/2048) (isub (-4720172317/5000000000) (-293518721/312500000) (imul_py (-9416589131/10000000000) (-376654183/400000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-23755503/10000000000) (23755503/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-429018833/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-65982791/200000000) := sin_encl2 _ (7137/2048) (iadd (-429018833/1250000000) (-65982791/200000000) (imul_py (-134627481/400000000) (-3365603189/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-66463639/10000000000) (66463639/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2044728577/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-80444781/400000000) := imul_px (-2044728577/10000000000) (-80444781/400000000) hp19 hc19 (by norm_num)
  have hi19 : (-74338563/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-141280681/2000000000) := imul_px (-74338563/1000000000) (-141280681/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-20096070449/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-121669447/62500000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (29573872961/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (30234339383/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp129 rp130 h1 h2
  have hx20 : (3710605/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3725683/1048576) := imul_nn (3710605/1048576) (3725683/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3631/1024) (7539/1048576) (by norm_num) hx20
  have hc20 : (-1844408037/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9165236387/10000000000) := cos_encl2 _ (3631/1024) (isub (-1844408037/2000000000) (-9165236387/10000000000) (imul_py (-9193757099/10000000000) (-9193519473/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-14141543/5000000000) (14141543/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3999906921/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3867603601/10000000000) := sin_encl2 _ (3631/1024) (iadd (-3999906921/10000000000) (-3867603601/10000000000) (imul_py (-3933806099/10000000000) (-3933704423/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-33050411/5000000000) (33050411/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1944919011/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-955224453/5000000000) := imul_px (-1944919011/10000000000) (-955224453/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-26361761/312500000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-403091571/5000000000) := imul_px (-26361761/312500000) (-403091571/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1102049473/500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-10688780213/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (28730296609/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (29428156241/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp131 rp132 h1 h2
  have hx21 : (1885519/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1893041/524288) := imul_nn (1885519/524288) (1893041/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1845/512) (3761/524288) (by norm_num) hx21
  have hc21 : (-4491970877/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-35679083/40000000) := cos_encl2 _ (1845/512) (isub (-4491970877/5000000000) (-35679083/40000000) (imul_py (-8951971419/10000000000) (-1790348217/2000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-6394067/2000000000) (6394067/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-904184199/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4392371703/10000000000) := sin_encl2 _ (1845/512) (iadd (-904184199/2000000000) (-4392371703/10000000000) (imul_py (-891340737/2000000000) (-4456589013/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-6421731/1000000000) (6421731/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-923640617/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1812400499/10000000000) := imul_px (-923640617/5000000000) (-1812400499/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-929593351/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-178496441/2000000000) := imul_px (-929593351/10000000000) (-178496441/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-11944135347/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-927598437/400000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (13900351629/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (7133918509/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp133 rp134 h1 h2
  have hx22 : (3828659/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3844173/1048576) := imul_nn (3828659/1048576) (3844173/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7493/2048) (7757/1048576) (by norm_num) hx22
  have hc22 : (-8729142029/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-865576207/1000000000) := cos_encl2 _ (7493/2048) (isub (-8729142029/10000000000) (-865576207/1000000000) (imul_py (-271642843/312500000) (-8692333123/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-36571053/10000000000) (36571053/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1001581507/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2439581519/5000000000) := sin_encl2 _ (7493/2048) (iadd (-1001581507/2000000000) (-2439581519/5000000000) (imul_py (-2471801461/5000000000) (-4943467651/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-64304613/10000000000) (64304613/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1752029207/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1716447971/10000000000) := imul_px (-1752029207/10000000000) (-1716447971/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-502569453/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-483771933/5000000000) := imul_px (-502569453/5000000000) (-483771933/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-25640299901/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-389162639/156250000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (418680693/156250000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (2756813017/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp135 rp136 h1 h2
  have hx23 : (3883269/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3899131/1048576) := imul_nn (3883269/1048576) (3899131/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (475/128) (7931/1048576) (by norm_num) hx23
  have hc23 : (-4231658599/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-838152861/1000000000) := cos_encl2 _ (475/128) (isub (-4231658599/5000000000) (-838152861/1000000000) (imul_py (-2105635841/2500000000) (-2105575611/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-20386917/5000000000) (20386917/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-272725413/500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-665868089/1250000000) := sin_encl2 _ (475/128) (iadd (-272725413/500000000) (-665868089/1250000000) (imul_py (-2695401793/5000000000) (-2695324693/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-31852337/5000000000) (31852337/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-331979117/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-324768187/2000000000) := imul_px (-331979117/2000000000) (-324768187/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-267445789/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-206408909/2000000000) := imul_px (-267445789/2500000000) (-206408909/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (-13650097743/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-26530249831/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (6431445299/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (42457737/16000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3218529/16777216) := rpow_mid 24 (by norm_num) rp137 rp138 h1 h2
  have hx24 : (1968217/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1976231/524288) := imul_nn (1968217/524288) (1976231/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (963/256) (4007/524288) (by norm_num) hx24
  have hc24 : (-8182466723/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8093399273/10000000000) := cos_encl2 _ (963/256) (isub (-8182466723/10000000000) (-8093399273/10000000000) (imul_py (-4069025919/5000000000) (-4068907079/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-8882977/2000000000) (8882977/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2936787447/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5749011041/10000000000) := sin_encl2 _ (963/256) (iadd (-2936787447/5000000000) (-5749011041/10000000000) (imul_py (-5811377831/10000000000) (-726401013/1250000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-62197063/10000000000) (62197063/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1569718507/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1533473671/10000000000) := imul_px (-1569718507/10000000000) (-1533473671/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-563391183/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-544638709/5000000000) := imul_px (-563391183/5000000000) (-544638709/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-28869913993/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-14031861751/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (2459899883/1000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (25446808207/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (787747/4194304) := rpow_mid 25 (by norm_num) rp139 rp140 h1 h2
  have hx25 : (3986997/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4003275/1048576) := imul_nn (3986997/1048576) (4003275/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7803/2048) (8139/1048576) (by norm_num) hx25
  have hc25 : (-1579168199/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7799390057/10000000000) := cos_encl2 _ (7803/2048) (isub (-1579168199/2000000000) (-7799390057/10000000000) (imul_py (-7847733729/10000000000) (-7847497323/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-24053633/5000000000) (24053633/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-3129371017/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6136727811/10000000000) := sin_encl2 _ (7803/2048) (iadd (-3129371017/5000000000) (-6136727811/10000000000) (imul_py (-247913131/400000000) (-619764157/1000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-60913759/10000000000) (60913759/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-296589139/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1446525329/10000000000) := imul_px (-296589139/2000000000) (-1446525329/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-9403811/80000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-569078617/5000000000) := imul_px (-9403811/80000000) (-569078617/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-3794107461/1250000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-29510248831/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (4684704491/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (24308650973/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (385929/2097152) := rpow_mid 26 (by norm_num) rp141 rp142 h1 h2
  have hx26 : (4035577/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4051975/1048576) := imul_nn (4035577/1048576) (4051975/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3949/1024) (8199/1048576) (by norm_num) hx26
  have hc26 : (-3801576751/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1500082457/2000000000) := cos_encl2 _ (3949/1024) (isub (-3801576751/5000000000) (-1500082457/2000000000) (imul_py (-1887974581/2500000000) (-7551667463/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-25627589/5000000000) (25627589/5000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1322822231/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-259832461/400000000) := sin_encl2 _ (3949/1024) (iadd (-1322822231/2000000000) (-259832461/400000000) (imul_py (-3277530767/5000000000) (-3277430573/5000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-59049621/10000000000) (59049621/10000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1399172511/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-681403929/5000000000) := imul_px (-1399172511/10000000000) (-681403929/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (-304290927/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-147534273/1250000000) := imul_px (-304290927/2500000000) (-147534273/1250000000) hp26 hs26 (by norm_num)
  have hS26 : (-31752032199/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-30873056689/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (22206358747/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (23128376789/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3027485/16777216) := rpow_mid 27 (by norm_num) rp143 rp144 h1 h2
  have hx27 : (1020553/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1024631/262144) := imul_nn (1020553/262144) (1024631/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7989/2048) (2039/262144) (by norm_num) hx27
  have hc27 : (-913352579/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1439902159/2000000000) := cos_encl2 _ (7989/2048) (isub (-913352579/1250000000) (-1439902159/2000000000) (imul_py (-362663771/500000000) (-7253056007/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-13386303/2500000000) (13386303/2500000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-867557049/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6827413763/10000000000) := sin_encl2 _ (7989/2048) (iadd (-867557049/1250000000) (-6827413763/10000000000) (imul_py (-6884039199/10000000000) (-1720957739/2500000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-56417193/10000000000) (56417193/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-10548253/80000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1282546489/10000000000) := imul_px (-10548253/80000000) (-1282546489/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1252420403/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1216259799/10000000000) := imul_px (-1252420403/10000000000) (-1216259799/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-2066910239/625000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-16077801589/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (2619242293/1250000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (2191211699/1000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2932397/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2970821/16777216) := rpow_mid 28 (by norm_num) rp145 rp146 h1 h2
  have hx28 : (4127099/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4143749/1048576) := imul_nn (4127099/1048576) (4143749/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8077/2048) (8325/1048576) (by norm_num) hx28
  have hc28 : (-7007950913/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-861697001/1250000000) := cos_encl2 _ (8077/2048) (isub (-7007950913/10000000000) (-861697001/1250000000) (imul_py (-1390174599/2000000000) (-3475326963/5000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-28538959/5000000000) (28538959/5000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-7244438747/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1426768299/2000000000) := sin_encl2 _ (8077/2048) (iadd (-7244438747/10000000000) (-1426768299/2000000000) (imul_py (-1797313353/2500000000) (-718902683/1000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-11037067/2000000000) (11037067/2000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1240931019/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-301222527/2500000000) := imul_px (-1240931019/10000000000) (-301222527/2500000000) hp28 hc28 (by norm_num)
  have hi28 : (-641403519/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-623442393/5000000000) := imul_px (-641403519/5000000000) (-623442393/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-34311494843/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-16680246643/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (9835565653/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5166308051/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_nx (15898360081/10000000000) (8242800519/5000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (4647304771/2000000000) (24507673817/10000000000) hT hI28 (by norm_num)
  have e3 := icmul (-8686517133/2500000000) (-2108557689/625000000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (1097203851/2500000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (7256351831/10000000000) := iadd (1097203851/2500000000) (7256351831/10000000000) (iadd (1222965123/312500000) (8198654971/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1271602763/312500000) (-19703541347/5000000000) hT hS28 (by norm_num)
  have f2 := imul_py (-4964499143/5000000000) (-9374523513/10000000000) hM hI28 (by norm_num)
  have f3 := icmul (-4489824633/1250000000) (-4364096751/1250000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (719201821/2000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (402532041/625000000) := isub (719201821/2000000000) (402532041/625000000) (isub (-31316764903/10000000000) (-3684760551/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1097203851/2500000000)^2 ≤ PRe 28 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (719201821/2000000000)^2 ≤ PIm 28 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 28 σ t (133/256) (67/128) (759/640) (2970821/16777216) (1097203851/2500000000) (719201821/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (759/640) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  refine ⟨33, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (759/640) ≤ t ∧ t ≤ (381/320) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (107745/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (108191/131072) := imul_nn (107745/131072) (108191/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1687/2048) (223/131072) (by norm_num) hx2
  have hc2 : (1356479413/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6807372099/10000000000) := cos_encl2 _ (1687/2048) (isub (1356479413/2000000000) (6807372099/10000000000) (imul_nn (424679979/625000000) (13589779/20000000) pt147.1 hd2.1 (by norm_num)) (imul_px (-12482599/10000000000) (12482599/10000000000) pt147.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7325286273/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7348417933/10000000000) := sin_encl2 _ (1687/2048) (iadd (7325286273/10000000000) (7348417933/10000000000) (imul_nn (7336846793/10000000000) (7336857413/10000000000) pt147.2 hd2.1 (by norm_num)) (imul_px (-289013/250000000) (289013/250000000) pt147.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1182847129/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4761688783/10000000000) := imul_nn (1182847129/2500000000) (4761688783/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5110107093/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5140144939/10000000000) := imul_nn (5110107093/10000000000) (5140144939/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3682847129/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14761688783/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5110107093/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5140144939/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (683087/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (686001/524288) := imul_nn (683087/524288) (686001/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1337/1024) (1457/524288) (by norm_num) hx3
  have hc3 : (2593539987/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2647188157/10000000000) := cos_encl2 _ (1337/1024) (isub (2593539987/10000000000) (2647188157/10000000000) (imul_nn (655089753/2500000000) (655092283/2500000000) pt148.1 hd3.1 (by norm_num)) (imul_px (-1072761/400000000) (1072761/400000000) pt148.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (482162961/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9657860537/10000000000) := sin_encl2 _ (1337/1024) (iadd (482162961/500000000) (9657860537/10000000000) (imul_nn (1930108249/2000000000) (603161157/625000000) pt148.2 hd3.1 (by norm_num)) (imul_px (-291281/400000000) (291281/400000000) pt148.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1465593097/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1502343643/10000000000) := imul_nn (1465593097/10000000000) (1502343643/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1089868999/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1370267669/2500000000) := imul_nn (1089868999/2000000000) (1370267669/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (16196981613/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8132016213/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1319931511/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2124243123/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (107745/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (108191/65536) := imul_nn (107745/65536) (108191/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1687/1024) (223/65536) (by norm_num) hx4
  have hc4 : (-199955623/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-731963751/10000000000) := cos_encl2 _ (1687/1024) (isub (-199955623/2500000000) (-731963751/10000000000) (imul_py (-765895339/10000000000) (-95736363/1250000000) pt149.1 hd4.1 (by norm_num)) (imul_px (-33927153/10000000000) (33927153/10000000000) pt149.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1993592647/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9973233199/10000000000) := sin_encl2 _ (1687/1024) (iadd (1993592647/2000000000) (9973233199/10000000000) (imul_nn (1994113871/2000000000) (9970627079/10000000000) pt149.2 hd4.1 (by norm_num)) (imul_nx (-65153/250000000) (65153/250000000) pt149.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-24458881/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-356205353/10000000000) := imul_px (-24458881/625000000) (-356205353/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2425421927/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2439882609/5000000000) := imul_nn (2425421927/5000000000) (2439882609/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (15805639517/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15907827073/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7705147971/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15500980833/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (2001409/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2009599/1048576) := imul_nn (2001409/1048576) (2009599/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3917/2048) (4095/1048576) (by norm_num) hx5
  have hc5 : (-423580183/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1657514107/5000000000) := cos_encl2 _ (3917/2048) (isub (-423580183/1250000000) (-1657514107/5000000000) (imul_py (-167592381/500000000) (-1675911029/5000000000) pt150.1 hd5.1 (by norm_num)) (imul_px (-9198461/2500000000) (9198461/2500000000) pt150.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9408362357/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4717307061/5000000000) := sin_encl2 _ (3917/2048) (iadd (9408362357/10000000000) (4717307061/5000000000) (imul_nn (2355363079/2500000000) (9421524163/10000000000) pt150.2 hd5.1 (by norm_num)) (imul_nx (-13089959/10000000000) (13089959/10000000000) pt150.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1477812619/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-718323893/5000000000) := imul_px (-1477812619/10000000000) (-718323893/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (815468351/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4114507819/10000000000) := imul_nn (815468351/2000000000) (4114507819/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7163913449/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14471179287/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19487637697/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4903872163/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1113849/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1118471/524288) := imul_nn (1113849/524288) (1118471/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (545/256) (2311/524288) (by norm_num) hx6
  have hc6 : (-5333228929/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-131459927/250000000) := cos_encl2 _ (545/256) (isub (-5333228929/10000000000) (-131459927/250000000) (imul_py (-5295838729/10000000000) (-66197341/125000000) pt151.1 hd6.1 (by norm_num)) (imul_px (-186951/50000000) (186951/50000000) pt151.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1691829991/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4252959617/5000000000) := sin_encl2 _ (545/256) (iadd (1691829991/2000000000) (4252959617/5000000000) (imul_nn (8482493391/10000000000) (4241287899/5000000000) pt151.2 hd6.1 (by norm_num)) (imul_nx (-5835859/2500000000) (5835859/2500000000) pt151.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2117172121/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2072904777/10000000000) := imul_px (-2117172121/10000000000) (-2072904777/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3334668737/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1688329463/5000000000) := imul_nn (3334668737/10000000000) (1688329463/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (12210654777/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1239827451/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11411153217/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11496073789/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (604957/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (607459/262144) := imul_nn (604957/262144) (607459/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (37/16) (1251/262144) (by norm_num) hx7
  have hc7 : (-6790636639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1680046817/2500000000) := cos_encl2 _ (37/16) (isub (-6790636639/10000000000) (-1680046817/2500000000) (imul_py (-422215651/625000000) (-6755373491/10000000000) pt152.1 hd7.1 (by norm_num)) (imul_px (-35186223/10000000000) (35186223/10000000000) pt152.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7340864987/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3702712741/5000000000) := sin_encl2 _ (37/16) (iadd (7340864987/10000000000) (3702712741/5000000000) (imul_nn (1474620651/2000000000) (3686593607/5000000000) pt152.2 hd7.1 (by norm_num)) (imul_nx (-8059567/2500000000) (8059567/2500000000) pt152.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2489757277/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2445267497/10000000000) := imul_px (-2489757277/10000000000) (-2445267497/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (166944553/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2715166923/10000000000) := imul_nn (166944553/625000000) (2715166923/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3888359/4000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9953007013/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12746709641/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25707314501/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (323235/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (324573/131072) := imul_nn (323235/131072) (324573/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5061/2048) (669/131072) (by norm_num) hx8
  have hc8 : (-3933717959/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1950977673/2500000000) := cos_encl2 _ (5061/2048) (isub (-3933717959/5000000000) (-1950977673/2500000000) (imul_py (-7835724339/10000000000) (-7835622271/10000000000) pt153.1 hd8.1 (by norm_num)) (imul_px (-31711579/10000000000) (31711579/10000000000) pt153.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3086464729/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (78162481/125000000) := sin_encl2 _ (5061/2048) (iadd (3086464729/5000000000) (78162481/125000000) (imul_nn (388307719/625000000) (3106502217/5000000000) pt153.2 hd8.1 (by norm_num)) (imul_nx (-19997023/5000000000) (19997023/5000000000) pt153.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2692635957/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-662321123/2500000000) := imul_px (-2692635957/10000000000) (-662321123/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (8185923/39062500) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (214009351/1000000000) := imul_nn (8185923/39062500) (214009351/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (7028261543/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7303722521/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2758901557/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27847408011/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2732179/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2743149/1048576) := imul_nn (2732179/1048576) (2743149/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5347/2048) (5485/1048576) (by norm_num) hx9
  have hc9 : (-8650740487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8597666633/10000000000) := cos_encl2 _ (5347/2048) (isub (-8650740487/10000000000) (-8597666633/10000000000) (imul_py (-2156065639/2500000000) (-2156036141/2500000000) pt154.1 hd9.1 (by norm_num)) (imul_px (-26477931/10000000000) (26477931/10000000000) pt154.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (627080667/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5106939963/10000000000) := sin_encl2 _ (5347/2048) (iadd (627080667/1250000000) (5106939963/10000000000) (imul_nn (5061758023/10000000000) (1265456819/2500000000) pt154.2 hd9.1 (by norm_num)) (imul_nx (-45112687/10000000000) (45112687/10000000000) pt154.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-696565909/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2745500887/10000000000) := imul_px (-696565909/2500000000) (-2745500887/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (200246253/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (411215697/2500000000) := imul_nn (200246253/1250000000) (411215697/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (4241997907/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2279110817/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14595492797/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29492270799/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2863369/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2875127/1048576) := imul_nn (2863369/1048576) (2875127/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1401/512) (5879/1048576) (by norm_num) hx10
  have hc10 : (-9212086247/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4583866013/5000000000) := cos_encl2 _ (1401/512) (isub (-9212086247/10000000000) (-4583866013/5000000000) (imul_py (-4594990679/5000000000) (-1837967383/2000000000) pt155.1 hd10.1 (by norm_num)) (imul_px (-22104889/10000000000) (22104889/10000000000) pt155.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (778206353/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (124816993/312500000) := sin_encl2 _ (1401/512) (iadd (778206353/2000000000) (124816993/312500000) (imul_nn (1971278393/5000000000) (788523751/2000000000) pt155.2 hd10.1 (by norm_num)) (imul_nx (-51525021/10000000000) (51525021/10000000000) pt155.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1405086979/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-69289979/250000000) := imul_px (-1405086979/5000000000) (-69289979/250000000) hp10 hc10 (by norm_num)
  have hi10 : (1176341143/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (609212643/5000000000) := imul_nn (1176341143/10000000000) (609212643/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1431823949/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (893311237/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30367326737/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6142139217/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (745473/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (748543/262144) := imul_nn (745473/262144) (748543/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1459/512) (1535/262144) (by norm_num) hx11
  have hc11 : (-9593604039/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4779864573/5000000000) := cos_encl2 _ (1459/512) (isub (-9593604039/10000000000) (-4779864573/5000000000) (imul_py (-2394187171/2500000000) (-9576584501/10000000000) pt156.1 hd11.1 (by norm_num)) (imul_px (-3371071/2000000000) (3371071/2000000000) pt156.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2822394681/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2934598491/10000000000) := sin_encl2 _ (1459/512) (iadd (2822394681/10000000000) (2934598491/10000000000) (imul_nn (2878471911/10000000000) (2878521261/10000000000) pt156.2 hd11.1 (by norm_num)) (imul_nx (-5607723/1000000000) (5607723/1000000000) pt156.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-278621047/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-343810631/1250000000) := imul_px (-278621047/1000000000) (-343810631/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (406023761/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (426138551/5000000000) := imul_nn (406023761/5000000000) (426138551/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-1354386521/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-481931287/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31179374259/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31562973187/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3089819/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3102309/1048576) := imul_nn (3089819/1048576) (3102309/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6047/2048) (6245/1048576) (by norm_num) hx12
  have hc12 : (-9833195603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9810647819/10000000000) := cos_encl2 _ (6047/2048) (isub (-9833195603/10000000000) (-9810647819/10000000000) (imul_py (-9822008809/10000000000) (-9821834613/10000000000) pt157.1 hd12.1 (by norm_num)) (imul_px (-5593397/5000000000) (5593397/5000000000) pt157.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (363960989/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1936832059/10000000000) := sin_encl2 _ (6047/2048) (iadd (363960989/2000000000) (1936832059/10000000000) (imul_nn (375660369/2000000000) (1878335159/10000000000) pt157.2 hd12.1 (by norm_num)) (imul_nx (-584969/100000000) (584969/100000000) pt157.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-136524957/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2697919729/10000000000) := imul_px (-136524957/500000000) (-2697919729/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (500444797/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (537822951/10000000000) := imul_nn (500444797/10000000000) (537822951/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-4084885661/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3661782303/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1979988691/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16050398069/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3189569/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3202239/1048576) := imul_nn (3189569/1048576) (3202239/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3121/1024) (6335/1048576) (by norm_num) hx13
  have hc13 : (-2490437577/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4975129201/5000000000) := cos_encl2 _ (3121/1024) (isub (-2490437577/2500000000) (-4975129201/5000000000) (imul_py (-1991219041/2000000000) (-1991182701/2000000000) pt158.1 hd13.1 (by norm_num)) (imul_px (-5655103/10000000000) (5655103/10000000000) pt158.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (175174303/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (996188631/10000000000) := sin_encl2 _ (3121/1024) (iadd (175174303/2000000000) (996188631/10000000000) (imul_nn (936021531/10000000000) (187207723/2000000000) pt158.2 hd13.1 (by norm_num)) (imul_nx (-234961/39062500) (234961/39062500) pt158.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2654353969/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2624857657/10000000000) := imul_px (-2654353969/10000000000) (-2624857657/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (2310531/100000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (265439021/10000000000) := imul_nn (2310531/100000000) (265439021/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-673923963/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-157165999/250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7977718039/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (32366235159/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (410171/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (411845/131072) := imul_nn (410171/131072) (411845/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3211/1024) (837/131072) (by norm_num) hx14
  have hc14 : (-10000202459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9999251373/10000000000) := cos_encl2 _ (3211/1024) (isub (-10000202459/10000000000) (-9999251373/10000000000) (imul_py (-9999828861/10000000000) (-9999624971/10000000000) pt159.1 hd14.1 (by norm_num)) (imul_px (-186799/5000000000) (186799/5000000000) pt159.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-2676903/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (30590317/2500000000) := sin_encl2 _ (3211/1024) (iadd (-2676903/5000000000) (30590317/2500000000) (imul_nn (29251567/5000000000) (7313041/1250000000) pt159.2 hd14.1 (by norm_num)) (imul_nx (-3192847/500000000) (3192847/500000000) pt159.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1282350753/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-63453841/250000000) := imul_px (-1282350753/5000000000) (-63453841/250000000) hp14 hc14 (by norm_num)
  have hi14 : (-171633/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (15690689/5000000000) := imul_px (-171633/1250000000) (15690689/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-581496321/625000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-689437/781250) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (7977374773/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32397616537/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3367265/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3380895/1048576) := imul_nn (3367265/1048576) (3380895/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3295/1024) (6815/1048576) (by norm_num) hx15
  have hc15 : (-1995188579/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-311432483/312500000) := cos_encl2 _ (3295/1024) (isub (-1995188579/2000000000) (-311432483/312500000) (imul_py (-1246374559/1250000000) (-9970785879/10000000000) pt160.1 hd15.1 (by norm_num)) (imul_nx (-4946423/10000000000) (4946423/10000000000) pt160.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-206468899/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-348125357/5000000000) := sin_encl2 _ (3295/1024) (iadd (-206468899/2500000000) (-348125357/5000000000) (imul_py (-761071193/10000000000) (-761055117/10000000000) pt160.2 hd15.1 (by norm_num)) (imul_nx (-64804403/10000000000) (64804403/10000000000) pt160.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-493812627/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1220302429/5000000000) := imul_px (-493812627/2000000000) (-1220302429/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-5110141/250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-85254879/5000000000) := imul_px (-5110141/250000000) (-85254879/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-11773004271/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5632699229/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (7926273363/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32227106779/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3447459/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3461469/1048576) := imul_nn (3447459/1048576) (3461469/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6747/2048) (7005/1048576) (by norm_num) hx16
  have hc16 : (-9893596251/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2468258519/2500000000) := cos_encl2 _ (6747/2048) (isub (-9893596251/10000000000) (-2468258519/2500000000) (imul_py (-2470856359/2500000000) (-9883204891/10000000000) pt161.1 hd16.1 (by norm_num)) (imul_nx (-2034163/2000000000) (2034163/2000000000) pt161.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1588491763/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-728202783/5000000000) := sin_encl2 _ (6747/2048) (iadd (-1588491763/10000000000) (-728202783/5000000000) (imul_py (-380616413/2500000000) (-1522431677/10000000000) pt161.2 hd16.1 (by norm_num)) (imul_nx (-66026111/10000000000) (66026111/10000000000) pt161.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2368536667/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-46763/200000) := imul_px (-2368536667/10000000000) (-46763/200000) hp16 hc16 (by norm_num)
  have hi16 : (-38028649/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-344908631/10000000000) := imul_px (-38028649/1000000000) (-344908631/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-7070770469/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6801774229/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15662403481/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (7970549537/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3523229/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3537251/1048576) := imul_nn (3523229/1048576) (3537251/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6895/2048) (7011/1048576) (by norm_num) hx17
  have hc17 : (-9762627569/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4866280533/5000000000) := cos_encl2 _ (6895/2048) (isub (-9762627569/10000000000) (-4866280533/5000000000) (imul_py (-4873851631/5000000000) (-9747485373/10000000000) pt162.1 hd17.1 (by norm_num)) (imul_nx (-14924307/10000000000) (14924307/10000000000) pt162.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1148638799/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2166877307/10000000000) := sin_encl2 _ (6895/2048) (iadd (-1148638799/5000000000) (-2166877307/10000000000) (imul_py (-174383/781250) (-446410501/2000000000) pt162.2 hd17.1 (by norm_num)) (imul_nx (-32587599/5000000000) (32587599/5000000000) pt162.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2265253067/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-446683821/2000000000) := imul_px (-2265253067/10000000000) (-446683821/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (-13326113/250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-248626499/5000000000) := imul_px (-13326113/250000000) (-248626499/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3281358801/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-15836967563/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (15395881221/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (627698903/200000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (898575/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (902129/262144) := imul_nn (898575/262144) (902129/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3517/1024) (1777/262144) (by norm_num) hx18
  have hc18 : (-959345883/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4777042207/5000000000) := cos_encl2 _ (3517/1024) (isub (-959345883/1000000000) (-4777042207/5000000000) (imul_py (-1914776321/2000000000) (-9573661639/10000000000) pt163.1 hd18.1 (by norm_num)) (imul_nx (-783089/400000000) (783089/400000000) pt163.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1476470701/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-176442361/625000000) := sin_encl2 _ (3517/1024) (iadd (-1476470701/5000000000) (-176442361/625000000) (imul_py (-2888042767/10000000000) (-2887976411/10000000000) pt163.2 hd18.1 (by norm_num)) (imul_nx (-12979727/2000000000) (12979727/2000000000) pt163.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2161352659/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2128313039/10000000000) := imul_px (-2161352659/10000000000) (-2128313039/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-133056239/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-628882159/10000000000) := imul_px (-133056239/2000000000) (-628882159/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-2321018333/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-8982640301/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (30126481247/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (30756062991/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (457693/131072) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (459555/131072) := imul_nn (457693/131072) (459555/131072) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3583/1024) (931/131072) (by norm_num) hx19
  have hc19 : (-9392839071/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-467145033/500000000) := cos_encl2 _ (3583/1024) (isub (-9392839071/10000000000) (-467145033/500000000) (imul_py (-374719521/400000000) (-4683875853/5000000000) pt164.1 hd19.1 (by norm_num)) (imul_nx (-12425523/5000000000) (12425523/5000000000) pt164.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-142609041/400000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3432056757/10000000000) := sin_encl2 _ (3583/1024) (iadd (-142609041/400000000) (-3432056757/10000000000) (imul_py (-3498685521/10000000000) (-3498597261/10000000000) pt164.2 hd19.1 (by norm_num)) (imul_nx (-8317563/1250000000) (8317563/1250000000) pt164.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1028986913/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-252952493/1250000000) := imul_px (-1028986913/5000000000) (-252952493/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-2441069/31250000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-743364267/10000000000) := imul_px (-2441069/31250000) (-743364267/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-2062612049/1000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-9994450273/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (29345339167/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (7503174681/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3724905/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3740055/1048576) := imul_nn (3724905/1048576) (3740055/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3645/1024) (7575/1048576) (by norm_num) hx20
  have hc20 : (-573027533/625000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9109555063/10000000000) := cos_encl2 _ (3645/1024) (isub (-573027533/625000000) (-9109555063/10000000000) (imul_py (-9139117033/10000000000) (-4569439279/5000000000) pt165.1 hd20.1 (by norm_num)) (imul_nx (-5864699/2000000000) (5864699/2000000000) pt165.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1031288043/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3993002773/10000000000) := sin_encl2 _ (3645/1024) (iadd (-1031288043/2500000000) (-3993002773/10000000000) (imul_py (-63423913/156250000) (-4059024513/10000000000) pt165.2 hd20.1 (by norm_num)) (imul_nx (-3301087/500000000) (3301087/500000000) pt165.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1956375311/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-120074581/625000000) := imul_px (-1956375311/10000000000) (-120074581/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-110028879/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-842119083/10000000000) := imul_px (-110028879/1250000000) (-842119083/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-22582495801/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-10955046921/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (5693021627/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (29170579641/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3785849/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3800967/1048576) := imul_nn (3785849/1048576) (3800967/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7409/2048) (7559/1048576) (by norm_num) hx21
  have hc21 : (-1115125823/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8854699357/10000000000) := cos_encl2 _ (7409/2048) (isub (-1115125823/1250000000) (-8854699357/10000000000) (imul_py (-4443984221/5000000000) (-8887737499/10000000000) pt166.1 hd21.1 (by norm_num)) (imul_nx (-16519071/5000000000) (16519071/5000000000) pt166.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-929417153/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1129705769/2500000000) := sin_encl2 _ (7409/2048) (iadd (-929417153/2000000000) (-1129705769/2500000000) (imul_py (-4583013963/10000000000) (-2291447439/5000000000) pt166.2 hd21.1 (by norm_num)) (imul_nx (-32035901/5000000000) (32035901/5000000000) pt166.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1856285653/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-113793983/625000000) := imul_px (-1856285653/10000000000) (-113793983/625000000) hp21 hc21 (by norm_num)
  have hi21 : (-483483481/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-232290157/2500000000) := imul_px (-483483481/5000000000) (-232290157/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-12219390727/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2373079757/1000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (27498141173/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (28241419013/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (1921741/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1929523/524288) := imul_nn (1921741/524288) (1929523/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3761/1024) (3891/524288) (by norm_num) hx22
  have hc22 : (-8659298373/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4291931761/5000000000) := cos_encl2 _ (3761/1024) (isub (-8659298373/10000000000) (-4291931761/5000000000) (imul_py (-4310849833/5000000000) (-8621462229/10000000000) pt167.1 hd22.1 (by norm_num)) (imul_nx (-37598707/10000000000) (37598707/10000000000) pt167.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-160318039/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5002065949/10000000000) := sin_encl2 _ (3761/1024) (iadd (-160318039/312500000) (-5002065949/10000000000) (imul_py (-5066191359/10000000000) (-2533025919/5000000000) pt167.2 hd22.1 (by norm_num)) (imul_nx (-63985889/10000000000) (63985889/10000000000) pt167.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1759123339/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1722867747/10000000000) := imul_px (-1759123339/10000000000) (-1722867747/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-260546933/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1003964947/10000000000) := imul_px (-260546933/2500000000) (-1003964947/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-26197904793/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-25453665317/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (26455953441/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (13618727033/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (1949565/524288) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (1957507/524288) := imul_nn (1949565/524288) (1957507/524288) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7631/2048) (3971/524288) (by norm_num) hx23
  have hc23 : (-4190886911/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1037244003/1250000000) := cos_encl2 _ (7631/2048) (isub (-4190886911/5000000000) (-1037244003/1250000000) (imul_py (-8339982533/10000000000) (-8339743313/10000000000) pt168.1 hd23.1 (by norm_num)) (imul_nx (-41791289/10000000000) (41791289/10000000000) pt168.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1116167707/2000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2727172427/5000000000) := sin_encl2 _ (7631/2048) (iadd (-1116167707/2000000000) (-2727172427/5000000000) (imul_py (-1379417707/2500000000) (-5517512561/10000000000) pt168.2 hd23.1 (by norm_num)) (imul_nx (-63167707/10000000000) (63167707/10000000000) pt168.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1664161107/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1627460329/10000000000) := imul_px (-1664161107/10000000000) (-1627460329/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-1108048801/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1069749481/10000000000) := imul_px (-1108048801/10000000000) (-1069749481/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-278620659/100000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-13540562823/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (39606101/15625000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (5233540917/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (987985/262144) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (991919/262144) := imul_nn (987985/262144) (991919/262144) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3867/1024) (1967/262144) (by norm_num) hx24
  have hc24 : (-4048274843/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4003665993/5000000000) := cos_encl2 _ (3867/1024) (isub (-4048274843/5000000000) (-4003665993/5000000000) (imul_py (-322082167/400000000) (-8051827497/10000000000) pt169.1 hd24.1 (by norm_num)) (imul_nx (-44495511/10000000000) (44495511/10000000000) pt169.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-5849979/9765625) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2934687113/5000000000) := sin_encl2 _ (3867/1024) (iadd (-5849979/9765625) (-2934687113/5000000000) (imul_py (-592995983/1000000000) (-1482448223/2500000000) pt169.2 hd24.1 (by norm_num)) (imul_nx (-30209333/5000000000) (30209333/5000000000) pt169.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-393159593/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-768059199/5000000000) := imul_px (-393159593/2500000000) (-768059199/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1163544899/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1125974763/10000000000) := imul_px (-1163544899/10000000000) (-1125974763/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-1839669017/625000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-7154311011/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (24184359741/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (12520864911/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (4002351/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4018641/1048576) := imul_nn (4002351/1048576) (4018641/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7833/2048) (8145/1048576) (by norm_num) hx25
  have hc25 : (-7805137003/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3853421023/5000000000) := cos_encl2 _ (7833/2048) (isub (-7805137003/10000000000) (-3853421023/5000000000) (imul_py (-193902663/250000000) (-7755872529/10000000000) pt170.1 hd25.1 (by norm_num)) (imul_nx (-49030483/10000000000) (49030483/10000000000) pt170.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6372363191/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6251678897/10000000000) := sin_encl2 _ (7833/2048) (iadd (-6372363191/10000000000) (-6251678897/10000000000) (imul_py (-3156058129/5000000000) (-631192583/1000000000) pt170.2 hd25.1 (by norm_num)) (imul_nx (-60246933/10000000000) (60246933/10000000000) pt170.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-371114669/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1447446839/10000000000) := imul_px (-371114669/2500000000) (-1447446839/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-605979743/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1174147959/10000000000) := imul_px (-605979743/5000000000) (-1174147959/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-7729790737/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-30064690883/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (4594480051/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (23867581863/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (48859/262144) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (4051591/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4067705/1048576) := imul_nn (4051591/1048576) (4067705/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7929/2048) (8057/1048576) (by norm_num) hx26
  have hc26 : (-60024439/80000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1850088717/2500000000) := cos_encl2 _ (7929/2048) (isub (-60024439/80000000) (-1850088717/2500000000) (imul_py (-7451814861/10000000000) (-3725797441/5000000000) pt171.1 hd26.1 (by norm_num)) (imul_nx (-25620007/5000000000) (25620007/5000000000) pt171.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1681468777/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6611162423/10000000000) := sin_encl2 _ (7929/2048) (iadd (-1681468777/2500000000) (-6611162423/10000000000) (imul_py (-1333723439/2000000000) (-416776271/625000000) pt171.2 hd26.1 (by norm_num)) (imul_nx (-57257913/10000000000) (57257913/10000000000) pt171.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-699218289/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1361850227/10000000000) := imul_px (-699218289/5000000000) (-1361850227/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-125358403/1000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-152077387/1250000000) := imul_px (-125358403/1000000000) (-152077387/1250000000) hp26 hs26 (by norm_num)
  have hS26 : (-16158799763/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-3142654111/1000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (868752649/400000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (22650962767/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1533357/8388608) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (4098523/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4114981/1048576) := imul_nn (4098523/1048576) (4114981/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (8021/2048) (8229/1048576) (by norm_num) hx27
  have hc27 : (-899967317/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7089704029/10000000000) := cos_encl2 _ (8021/2048) (isub (-899967317/1250000000) (-7089704029/10000000000) (imul_py (-1786207823/2500000000) (-7144611273/10000000000) pt172.1 hd27.1 (by norm_num)) (imul_nx (-13726811/2500000000) (13726811/2500000000) pt172.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1763149451/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3470120069/5000000000) := sin_encl2 _ (8021/2048) (iadd (-1763149451/2500000000) (-3470120069/5000000000) (imul_py (-6996526697/10000000000) (-1399262249/2000000000) pt172.2 hd27.1 (by norm_num)) (imul_nx (-56071107/10000000000) (56071107/10000000000) pt172.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1316043077/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1279350349/10000000000) := imul_px (-1316043077/10000000000) (-1279350349/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-322286791/2500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-125237931/1000000000) := imul_px (-322286791/2500000000) (-125237931/1000000000) hp27 hs27 (by norm_num)
  have hS27 : (-33633642603/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-32705891459/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (20429669061/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (21398583457/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3009743/16777216) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (4143489/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4160127/1048576) := imul_nn (4143489/1048576) (4160127/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8109/2048) (8319/1048576) (by norm_num) hx28
  have hc28 : (-1723897109/2500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3389795189/5000000000) := cos_encl2 _ (8109/2048) (isub (-1723897109/2500000000) (-3389795189/5000000000) (imul_py (-6837697003/10000000000) (-6837481811/10000000000) pt173.1 hd28.1 (by norm_num)) (imul_nx (-57891433/10000000000) (57891433/10000000000) pt173.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3675613237/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3621250747/5000000000) := sin_encl2 _ (8109/2048) (iadd (-3675613237/5000000000) (-3621250747/5000000000) (imul_py (-7296978807/10000000000) (-7296749161/10000000000) pt173.2 hd28.1 (by norm_num)) (imul_nx (-54247667/10000000000) (54247667/10000000000) pt173.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-15462897/125000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1200492117/10000000000) := imul_px (-15462897/125000000) (-1200492117/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-164846349/1250000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1282461841/10000000000) := imul_px (-164846349/1250000000) (-1282461841/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-34870674363/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-4238297947/1250000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (19110898269/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1257257601/625000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1477887/8388608) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (4187385/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4204295/1048576) := imul_nn (4187385/1048576) (4204295/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8195/2048) (8455/1048576) (by norm_num) hx29
  have hc29 : (-1317288749/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-404001911/625000000) := cos_encl2 _ (8195/2048) (isub (-1317288749/2000000000) (-404001911/625000000) (imul_py (-3262671613/5000000000) (-1305026219/2000000000) pt174.1 hd29.1 (by norm_num)) (imul_nx (-61100519/10000000000) (61100519/10000000000) pt174.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1526041519/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7524729443/10000000000) := sin_encl2 _ (8195/2048) (iadd (-1526041519/2000000000) (-7524729443/10000000000) (imul_py (-947198961/1250000000) (-151546907/200000000) pt174.2 hd29.1 (by norm_num)) (imul_nx (-52615907/10000000000) (52615907/10000000000) pt174.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-29009639/250000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-561967923/5000000000) := imul_px (-29009639/250000000) (-561967923/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1344273641/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1308365277/10000000000) := imul_px (-1344273641/10000000000) (-1308365277/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-36031059923/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-17515159711/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4441656157/2500000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (18807756339/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (358277/2097152) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2904555/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (2114693/524288) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (2123131/524288) := imul_nn (2114693/524288) (2123131/524288) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8277/2048) (4219/524288) (by norm_num) hx30
  have hc30 : (-1569956383/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6153562861/10000000000) := cos_encl2 _ (8277/2048) (isub (-1569956383/2500000000) (-6153562861/10000000000) (imul_py (-6216794841/10000000000) (-388537097/625000000) pt175.1 hd30.1 (by norm_num)) (imul_nx (-63030691/10000000000) (63030691/10000000000) pt175.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3941372299/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7782436601/10000000000) := sin_encl2 _ (8277/2048) (iadd (-3941372299/5000000000) (-7782436601/10000000000) (imul_py (-1958179351/2500000000) (-1566492759/2000000000) pt175.2 hd30.1 (by norm_num)) (imul_nx (-25013597/5000000000) (25013597/5000000000) pt175.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1087194601/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-210254673/2000000000) := imul_px (-1087194601/10000000000) (-210254673/2000000000) hp30 hc30 (by norm_num)
  have hi30 : (-272939983/2000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1329549807/10000000000) := imul_px (-272939983/2000000000) (-1329549807/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-9279563631/2500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-36081592787/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (16401924713/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4369551633/2500000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1408901/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (713965/4194304) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4270319/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4287249/1048576) := imul_nn (4270319/1048576) (4287249/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8357/2048) (8465/1048576) (by norm_num) hx31
  have hc31 : (-597130877/1000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5840828147/10000000000) := cos_encl2 _ (8357/2048) (isub (-597130877/1000000000) (-5840828147/10000000000) (imul_py (-5906164687/10000000000) (-590597223/1000000000) pt176.1 hd31.1 (by norm_num)) (imul_nx (-65144083/10000000000) (65144083/10000000000) pt176.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-8117203669/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-4010790759/5000000000) := sin_encl2 _ (8357/2048) (iadd (-8117203669/10000000000) (-4010790759/5000000000) (imul_py (-8069524069/10000000000) (-4034630559/5000000000) pt176.2 hd31.1 (by norm_num)) (imul_nx (-119199/25000000) (119199/25000000) pt176.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-31764101/312500000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-12262387/125000000) := imul_px (-31764101/312500000) (-12262387/125000000) hp31 hc31 (by norm_num)
  have hi31 : (-1381730871/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-673628701/5000000000) := imul_px (-1381730871/10000000000) (-673628701/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-9533676439/2500000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-37062583747/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (7510096921/5000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (1613094913/1000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2771705/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2809489/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (1077395/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1081709/262144) := imul_nn (1077395/262144) (1081709/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (4217/1024) (2157/262144) (by norm_num) hx32
  have hc32 : (-5666845319/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1106059843/2000000000) := cos_encl2 _ (4217/1024) (isub (-5666845319/10000000000) (-1106059843/2000000000) (imul_py (-699833379/1250000000) (-2799238751/5000000000) pt177.1 hd32.1 (by norm_num)) (imul_nx (-68178287/10000000000) (68178287/10000000000) pt177.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-2082973607/2500000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8239478883/10000000000) := sin_encl2 _ (4217/1024) (iadd (-2082973607/2500000000) (-8239478883/10000000000) (imul_py (-1035728363/1250000000) (-8285546407/10000000000) pt177.2 hd32.1 (by norm_num)) (imul_nx (-11516881/2500000000) (11516881/2500000000) pt177.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-948961949/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-228410333/2500000000) := imul_px (-948961949/10000000000) (-228410333/2500000000) hp32 hc32 (by norm_num)
  have hi32 : (-55809893/400000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1361215401/10000000000) := imul_px (-55809893/400000000) (-1361215401/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-7816733541/2000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-37976225079/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (13624946517/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (14769733729/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2727747/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (172829/1048576) := rpow_mid 33 (by norm_num) rp179 rp180 h1 h2
  have hx33 : (4347963/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4365253/1048576) := imul_nn (4347963/1048576) (4365253/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8509/2048) (8645/1048576) (by norm_num) hx33
  have hc33 : (-1072300367/2000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5221408379/10000000000) := cos_encl2 _ (8509/2048) (isub (-1072300367/2000000000) (-5221408379/10000000000) (imul_py (-5291545027/10000000000) (-5291365187/10000000000) pt178.1 hd33.1 (by norm_num)) (imul_nx (-8744601/1250000000) (8744601/1250000000) pt178.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-8528881151/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-844134033/1000000000) := sin_encl2 _ (8509/2048) (iadd (-8528881151/10000000000) (-844134033/1000000000) (imul_py (-8485254931/10000000000) (-169699331/200000000) pt178.2 hd33.1 (by norm_num)) (imul_nx (-2181311/500000000) (2181311/500000000) pt178.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-883696557/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-106116243/1250000000) := imul_px (-883696557/10000000000) (-106116243/1250000000) hp33 hc33 (by norm_num)
  have hi33 : (-1405752183/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1372447059/10000000000) := imul_px (-1405752183/10000000000) (-1372447059/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-19983682131/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-38825155023/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (6109597167/5000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (1339728667/1000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have e1 := imul_nx (9327136851/5000000000) (3871838413/2000000000) hM hS33 (by norm_num)
  have e2 := imul_nn (724560039/500000000) (7975572221/5000000000) hT hI33 (by norm_num)
  have e3 := icmul (-29161986381/10000000000) (-3501836019/1250000000) (((33:ℕ)):ℝ) (by positivity) hr33 (by norm_num)
  have hPR : (3983488101/10000000000) ≤ PRe 33 σ t ∧ PRe 33 σ t ≤ (1459129671/2000000000) := iadd (3983488101/10000000000) (1459129671/2000000000) (iadd (16572737241/5000000000) (35310336507/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1903445723/400000000) (-9208841457/2000000000) hT hS33 (by norm_num)
  have f2 := imul_py (-6489310731/10000000000) (-5870941027/10000000000) hM hI33 (by norm_num)
  have f3 := icmul (-46389822039/10000000000) (-45290752947/10000000000) (((33:ℕ)):ℝ) (by positivity) hi33 (by norm_num)
  have hPI : (3575550899/10000000000) ≤ PIm 33 σ t ∧ PIm 33 σ t ≤ (1366985097/2000000000) := isub (3575550899/10000000000) (1366985097/2000000000) (isub (-40737502/9765625) (-19777448277/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3983488101/10000000000)^2 ≤ PRe 33 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3575550899/10000000000)^2 ≤ PIm 33 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 33 σ t (33/64) (133/256) (381/320) (172829/1048576) (3983488101/10000000000) (3575550899/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp33.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (759/640) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  refine ⟨29, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (759/640) ≤ t ∧ t ≤ (381/320) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp93 rp94 h1 h2
  have hx2 : (107745/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (108191/131072) := imul_nn (107745/131072) (108191/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1687/2048) (223/131072) (by norm_num) hx2
  have hc2 : (1356479413/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6807372099/10000000000) := cos_encl2 _ (1687/2048) (isub (1356479413/2000000000) (6807372099/10000000000) (imul_nn (424679979/625000000) (13589779/20000000) pt147.1 hd2.1 (by norm_num)) (imul_px (-12482599/10000000000) (12482599/10000000000) pt147.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7325286273/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7348417933/10000000000) := sin_encl2 _ (1687/2048) (iadd (7325286273/10000000000) (7348417933/10000000000) (imul_nn (7336846793/10000000000) (7336857413/10000000000) pt147.2 hd2.1 (by norm_num)) (imul_px (-289013/250000000) (289013/250000000) pt147.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4718595229/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4748813087/10000000000) := imul_nn (4718595229/10000000000) (4748813087/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2548144891/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (512624589/1000000000) := imul_nn (2548144891/5000000000) (512624589/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (14718595229/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14748813087/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2548144891/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (512624589/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp95 rp96 h1 h2
  have hx3 : (683087/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (686001/524288) := imul_nn (683087/524288) (686001/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1337/1024) (1457/524288) (by norm_num) hx3
  have hc3 : (2593539987/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2647188157/10000000000) := cos_encl2 _ (1337/1024) (isub (2593539987/10000000000) (2647188157/10000000000) (imul_nn (655089753/2500000000) (655092283/2500000000) pt148.1 hd3.1 (by norm_num)) (imul_px (-1072761/400000000) (1072761/400000000) pt148.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (482162961/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9657860537/10000000000) := sin_encl2 _ (1337/1024) (iadd (482162961/500000000) (9657860537/10000000000) (imul_nn (1930108249/2000000000) (603161157/625000000) pt148.2 hd3.1 (by norm_num)) (imul_px (-291281/400000000) (291281/400000000) pt148.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1459317173/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1495910129/10000000000) := imul_nn (1459317173/10000000000) (1495910129/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5426009953/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2728799493/5000000000) := imul_nn (5426009953/10000000000) (2728799493/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8088956201/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1015295201/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2104459947/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2645961219/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp97 rp98 h1 h2
  have hx4 : (107745/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (108191/65536) := imul_nn (107745/65536) (108191/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1687/1024) (223/65536) (by norm_num) hx4
  have hc4 : (-199955623/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-731963751/10000000000) := cos_encl2 _ (1687/1024) (isub (-199955623/2500000000) (-731963751/10000000000) (imul_py (-765895339/10000000000) (-95736363/1250000000) pt149.1 hd4.1 (by norm_num)) (imul_px (-33927153/10000000000) (33927153/10000000000) pt149.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1993592647/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9973233199/10000000000) := sin_encl2 _ (1687/1024) (iadd (1993592647/2000000000) (9973233199/10000000000) (imul_nn (1994113871/2000000000) (9970627079/10000000000) pt149.2 hd4.1 (by norm_num)) (imul_nx (-65153/250000000) (65153/250000000) pt149.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-389228603/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-88570411/2500000000) := imul_px (-389228603/10000000000) (-88570411/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (192985863/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4853411421/10000000000) := imul_nn (192985863/400000000) (4853411421/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15788683799/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3972610393/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1534694631/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15437256297/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp99 rp100 h1 h2
  have hx5 : (2001409/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2009599/1048576) := imul_nn (2001409/1048576) (2009599/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3917/2048) (4095/1048576) (by norm_num) hx5
  have hc5 : (-423580183/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1657514107/5000000000) := cos_encl2 _ (3917/2048) (isub (-423580183/1250000000) (-1657514107/5000000000) (imul_py (-167592381/500000000) (-1675911029/5000000000) pt150.1 hd5.1 (by norm_num)) (imul_px (-9198461/2500000000) (9198461/2500000000) pt150.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9408362357/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4717307061/5000000000) := sin_encl2 _ (3917/2048) (iadd (9408362357/10000000000) (4717307061/5000000000) (imul_nn (2355363079/2500000000) (9421524163/10000000000) pt150.2 hd5.1 (by norm_num)) (imul_nx (-13089959/10000000000) (13089959/10000000000) pt150.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-734275441/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-713822077/5000000000) := imul_px (-734275441/5000000000) (-713822077/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4051788597/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2044360703/5000000000) := imul_nn (4051788597/10000000000) (2044360703/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (14320132917/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7231398709/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19398734907/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19525977703/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp101 rp102 h1 h2
  have hx6 : (1113849/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1118471/524288) := imul_nn (1113849/524288) (1118471/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (545/256) (2311/524288) (by norm_num) hx6
  have hc6 : (-5333228929/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-131459927/250000000) := cos_encl2 _ (545/256) (isub (-5333228929/10000000000) (-131459927/250000000) (imul_py (-5295838729/10000000000) (-66197341/125000000) pt151.1 hd6.1 (by norm_num)) (imul_px (-186951/50000000) (186951/50000000) pt151.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1691829991/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4252959617/5000000000) := sin_encl2 _ (545/256) (iadd (1691829991/2000000000) (4252959617/5000000000) (imul_nn (8482493391/10000000000) (4241287899/5000000000) pt151.2 hd6.1 (by norm_num)) (imul_nx (-5835859/2500000000) (5835859/2500000000) pt151.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2102405717/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-5146117/25000000) := imul_px (-2102405717/10000000000) (-5146117/25000000) hp6 hc6 (by norm_num)
  have hi6 : (1655705141/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (83827703/250000000) := imul_nn (1655705141/5000000000) (83827703/250000000) hp6 hs6 (by norm_num)
  have hS6 : (15272159/12500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6202175309/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22710145189/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22879085823/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp103 rp104 h1 h2
  have hx7 : (604957/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (607459/262144) := imul_nn (604957/262144) (607459/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (37/16) (1251/262144) (by norm_num) hx7
  have hc7 : (-6790636639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1680046817/2500000000) := cos_encl2 _ (37/16) (isub (-6790636639/10000000000) (-1680046817/2500000000) (imul_py (-422215651/625000000) (-6755373491/10000000000) pt152.1 hd7.1 (by norm_num)) (imul_px (-35186223/10000000000) (35186223/10000000000) pt152.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7340864987/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3702712741/5000000000) := sin_encl2 _ (37/16) (iadd (7340864987/10000000000) (3702712741/5000000000) (imul_nn (1474620651/2000000000) (3686593607/5000000000) pt152.2 hd7.1 (by norm_num)) (imul_nx (-8059567/2500000000) (8059567/2500000000) pt152.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-123545193/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2426750669/10000000000) := imul_px (-123545193/500000000) (-2426750669/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1325442901/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (538921323/2000000000) := imul_nn (1325442901/5000000000) (538921323/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (487341167/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9977599949/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25361030991/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12786846219/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp105 rp106 h1 h2
  have hx8 : (323235/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (324573/131072) := imul_nn (323235/131072) (324573/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5061/2048) (669/131072) (by norm_num) hx8
  have hc8 : (-3933717959/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1950977673/2500000000) := cos_encl2 _ (5061/2048) (isub (-3933717959/5000000000) (-1950977673/2500000000) (imul_py (-7835724339/10000000000) (-7835622271/10000000000) pt153.1 hd8.1 (by norm_num)) (imul_px (-31711579/10000000000) (31711579/10000000000) pt153.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3086464729/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (78162481/125000000) := sin_encl2 _ (5061/2048) (iadd (3086464729/5000000000) (78162481/125000000) (imul_nn (388307719/625000000) (3106502217/5000000000) pt153.2 hd8.1 (by norm_num)) (imul_nx (-19997023/5000000000) (19997023/5000000000) pt153.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1335426243/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2627852271/10000000000) := imul_px (-1335426243/5000000000) (-2627852271/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2078643303/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2122780117/10000000000) := imul_nn (2078643303/10000000000) (2122780117/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3537985427/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3674873839/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13719837147/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5539294511/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp107 rp108 h1 h2
  have hx9 : (2732179/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2743149/1048576) := imul_nn (2732179/1048576) (2743149/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5347/2048) (5485/1048576) (by norm_num) hx9
  have hc9 : (-8650740487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8597666633/10000000000) := cos_encl2 _ (5347/2048) (isub (-8650740487/10000000000) (-8597666633/10000000000) (imul_py (-2156065639/2500000000) (-2156036141/2500000000) pt154.1 hd9.1 (by norm_num)) (imul_px (-26477931/10000000000) (26477931/10000000000) pt154.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (627080667/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5106939963/10000000000) := sin_encl2 _ (5347/2048) (iadd (627080667/1250000000) (5106939963/10000000000) (imul_nn (5061758023/10000000000) (1265456819/2500000000) pt154.2 hd9.1 (by norm_num)) (imul_nx (-45112687/10000000000) (45112687/10000000000) pt154.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-276245159/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1361018677/5000000000) := imul_px (-276245159/1000000000) (-1361018677/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (794139653/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (815402707/5000000000) := imul_nn (794139653/5000000000) (815402707/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (134797477/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1156927581/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (18142471/6250000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29327277969/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp109 rp110 h1 h2
  have hx10 : (2863369/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2875127/1048576) := imul_nn (2863369/1048576) (2875127/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1401/512) (5879/1048576) (by norm_num) hx10
  have hc10 : (-9212086247/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4583866013/5000000000) := cos_encl2 _ (1401/512) (isub (-9212086247/10000000000) (-4583866013/5000000000) (imul_py (-4594990679/5000000000) (-1837967383/2000000000) pt155.1 hd10.1 (by norm_num)) (imul_px (-22104889/10000000000) (22104889/10000000000) pt155.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (778206353/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (124816993/312500000) := sin_encl2 _ (1401/512) (iadd (778206353/2000000000) (124816993/312500000) (imul_nn (1971278393/5000000000) (788523751/2000000000) pt155.2 hd10.1 (by norm_num)) (imul_nx (-51525021/10000000000) (51525021/10000000000) pt155.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-22280089/80000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-686695517/2500000000) := imul_px (-22280089/80000000) (-686695517/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (582904051/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (48300611/400000000) := imul_nn (582904051/5000000000) (48300611/400000000) hp10 hs10 (by norm_num)
  have hS10 : (1528508139/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1836844/9765625) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15096880851/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7633698311/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp111 rp112 h1 h2
  have hx11 : (745473/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (748543/262144) := imul_nn (745473/262144) (748543/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1459/512) (1535/262144) (by norm_num) hx11
  have hc11 : (-9593604039/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4779864573/5000000000) := cos_encl2 _ (1459/512) (isub (-9593604039/10000000000) (-4779864573/5000000000) (imul_py (-2394187171/2500000000) (-9576584501/10000000000) pt156.1 hd11.1 (by norm_num)) (imul_px (-3371071/2000000000) (3371071/2000000000) pt156.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2822394681/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2934598491/10000000000) := sin_encl2 _ (1459/512) (iadd (2822394681/10000000000) (2934598491/10000000000) (imul_nn (2878471911/10000000000) (2878521261/10000000000) pt156.2 hd11.1 (by norm_num)) (imul_nx (-5607723/1000000000) (5607723/1000000000) pt156.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-11040937/40000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2724842147/10000000000) := imul_px (-11040937/40000000) (-2724842147/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (160895353/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (422165603/5000000000) := imul_nn (160895353/2000000000) (422165603/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-1231726111/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-843913891/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30998238467/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (627582489/200000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp113 rp114 h1 h2
  have hx12 : (3089819/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3102309/1048576) := imul_nn (3089819/1048576) (3102309/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6047/2048) (6245/1048576) (by norm_num) hx12
  have hc12 : (-9833195603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9810647819/10000000000) := cos_encl2 _ (6047/2048) (isub (-9833195603/10000000000) (-9810647819/10000000000) (imul_py (-9822008809/10000000000) (-9821834613/10000000000) pt157.1 hd12.1 (by norm_num)) (imul_px (-5593397/5000000000) (5593397/5000000000) pt157.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (363960989/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1936832059/10000000000) := sin_encl2 _ (6047/2048) (iadd (363960989/2000000000) (1936832059/10000000000) (imul_nn (375660369/2000000000) (1878335159/10000000000) pt157.2 hd12.1 (by norm_num)) (imul_nx (-584969/100000000) (584969/100000000) pt157.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1352061641/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1335929361/5000000000) := imul_px (-1352061641/5000000000) (-1335929361/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (495610667/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (133156933/2500000000) := imul_nn (495610667/10000000000) (133156933/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-3935849393/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3515772613/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (15746924567/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (15955876091/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp115 rp116 h1 h2
  have hx13 : (3189569/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3202239/1048576) := imul_nn (3189569/1048576) (3202239/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3121/1024) (6335/1048576) (by norm_num) hx13
  have hc13 : (-2490437577/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4975129201/5000000000) := cos_encl2 _ (3121/1024) (isub (-2490437577/2500000000) (-4975129201/5000000000) (imul_py (-1991219041/2000000000) (-1991182701/2000000000) pt158.1 hd13.1 (by norm_num)) (imul_px (-5655103/10000000000) (5655103/10000000000) pt158.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (175174303/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (996188631/10000000000) := sin_encl2 _ (3121/1024) (iadd (175174303/2000000000) (996188631/10000000000) (imul_nn (936021531/10000000000) (187207723/2000000000) pt158.2 hd13.1 (by norm_num)) (imul_nx (-234961/39062500) (234961/39062500) pt158.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-328486521/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-259868971/1000000000) := imul_px (-328486521/1250000000) (-259868971/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (114374833/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (52558561/2000000000) := imul_nn (114374833/5000000000) (52558561/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-6563741561/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-6114462323/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (79306497/25000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (32174544987/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp117 rp118 h1 h2
  have hx14 : (410171/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (411845/131072) := imul_nn (410171/131072) (411845/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3211/1024) (837/131072) (by norm_num) hx14
  have hc14 : (-10000202459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9999251373/10000000000) := cos_encl2 _ (3211/1024) (isub (-10000202459/10000000000) (-9999251373/10000000000) (imul_py (-9999828861/10000000000) (-9999624971/10000000000) pt159.1 hd14.1 (by norm_num)) (imul_px (-186799/5000000000) (186799/5000000000) pt159.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-2676903/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (30590317/2500000000) := sin_encl2 _ (3211/1024) (iadd (-2676903/5000000000) (30590317/2500000000) (imul_nn (29251567/5000000000) (7313041/1250000000) pt159.2 hd14.1 (by norm_num)) (imul_nx (-3192847/500000000) (3192847/500000000) pt159.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-63459951/250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-314015333/1250000000) := imul_px (-63459951/250000000) (-314015333/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-679491/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (7764883/2500000000) := imul_px (-679491/5000000000) (7764883/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-9102139601/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-8626584987/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (15860619909/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32205604519/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp119 rp120 h1 h2
  have hx15 : (3367265/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3380895/1048576) := imul_nn (3367265/1048576) (3380895/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3295/1024) (6815/1048576) (by norm_num) hx15
  have hc15 : (-1995188579/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-311432483/312500000) := cos_encl2 _ (3295/1024) (isub (-1995188579/2000000000) (-311432483/312500000) (imul_py (-1246374559/1250000000) (-9970785879/10000000000) pt160.1 hd15.1 (by norm_num)) (imul_nx (-4946423/10000000000) (4946423/10000000000) pt160.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-206468899/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-348125357/5000000000) := sin_encl2 _ (3295/1024) (iadd (-206468899/2500000000) (-348125357/5000000000) (imul_py (-761071193/10000000000) (-761055117/10000000000) pt160.2 hd15.1 (by norm_num)) (imul_nx (-64804403/10000000000) (64804403/10000000000) pt160.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-488616427/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-301865427/1250000000) := imul_px (-488616427/2000000000) (-301865427/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-101127379/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-42178889/2500000000) := imul_px (-101127379/5000000000) (-42178889/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-1443152717/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-11041508403/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1575949253/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32036888963/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp121 rp122 h1 h2
  have hx16 : (3447459/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3461469/1048576) := imul_nn (3447459/1048576) (3461469/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6747/2048) (7005/1048576) (by norm_num) hx16
  have hc16 : (-9893596251/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2468258519/2500000000) := cos_encl2 _ (6747/2048) (isub (-9893596251/10000000000) (-2468258519/2500000000) (imul_py (-2470856359/2500000000) (-9883204891/10000000000) pt161.1 hd16.1 (by norm_num)) (imul_nx (-2034163/2000000000) (2034163/2000000000) pt161.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1588491763/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-728202783/5000000000) := sin_encl2 _ (6747/2048) (iadd (-1588491763/10000000000) (-728202783/5000000000) (imul_py (-380616413/2500000000) (-1522431677/10000000000) pt161.2 hd16.1 (by norm_num)) (imul_nx (-66026111/10000000000) (66026111/10000000000) pt161.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2343022521/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-23129637/100000000) := imul_px (-2343022521/10000000000) (-23129637/100000000) hp16 hc16 (by norm_num)
  have hi16 : (-376190001/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-341193313/10000000000) := imul_px (-376190001/10000000000) (-341193313/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-13888244257/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-13354472103/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31142795059/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (633913913/200000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp123 rp124 h1 h2
  have hx17 : (3523229/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3537251/1048576) := imul_nn (3523229/1048576) (3537251/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6895/2048) (7011/1048576) (by norm_num) hx17
  have hc17 : (-9762627569/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4866280533/5000000000) := cos_encl2 _ (6895/2048) (isub (-9762627569/10000000000) (-4866280533/5000000000) (imul_py (-4873851631/5000000000) (-9747485373/10000000000) pt162.1 hd17.1 (by norm_num)) (imul_nx (-14924307/10000000000) (14924307/10000000000) pt162.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1148638799/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2166877307/10000000000) := sin_encl2 _ (6895/2048) (iadd (-1148638799/5000000000) (-2166877307/10000000000) (imul_py (-174383/781250) (-446410501/2000000000) pt162.2 hd17.1 (by norm_num)) (imul_nx (-32587599/5000000000) (32587599/5000000000) pt162.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2240321649/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-862827/3906250) := imul_px (-2240321649/10000000000) (-862827/3906250) hp17 hc17 (by norm_num)
  have hi17 : (-263588911/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-98356003/2000000000) := imul_px (-263588911/5000000000) (-98356003/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-8064282953/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-15563309223/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (30615617237/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (6240783127/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp125 rp126 h1 h2
  have hx18 : (898575/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (902129/262144) := imul_nn (898575/262144) (902129/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3517/1024) (1777/262144) (by norm_num) hx18
  have hc18 : (-959345883/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4777042207/5000000000) := cos_encl2 _ (3517/1024) (isub (-959345883/1000000000) (-4777042207/5000000000) (imul_py (-1914776321/2000000000) (-9573661639/10000000000) pt163.1 hd18.1 (by norm_num)) (imul_nx (-783089/400000000) (783089/400000000) pt163.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1476470701/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-176442361/625000000) := sin_encl2 _ (3517/1024) (iadd (-1476470701/5000000000) (-176442361/625000000) (imul_py (-2888042767/10000000000) (-2887976411/10000000000) pt163.2 hd18.1 (by norm_num)) (imul_nx (-12979727/2000000000) (12979727/2000000000) pt163.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-213708713/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-210441817/1000000000) := imul_px (-213708713/1000000000) (-210441817/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (-164453019/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-621821611/10000000000) := imul_px (-164453019/2500000000) (-621821611/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-4566413259/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-17667727393/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (29957805161/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3822761753/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp127 rp128 h1 h2
  have hx19 : (457693/131072) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (459555/131072) := imul_nn (457693/131072) (459555/131072) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3583/1024) (931/131072) (by norm_num) hx19
  have hc19 : (-9392839071/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-467145033/500000000) := cos_encl2 _ (3583/1024) (isub (-9392839071/10000000000) (-467145033/500000000) (imul_py (-374719521/400000000) (-4683875853/5000000000) pt164.1 hd19.1 (by norm_num)) (imul_nx (-12425523/5000000000) (12425523/5000000000) pt164.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-142609041/400000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3432056757/10000000000) := sin_encl2 _ (3583/1024) (iadd (-142609041/400000000) (-3432056757/10000000000) (imul_py (-3498685521/10000000000) (-3498597261/10000000000) pt164.2 hd19.1 (by norm_num)) (imul_nx (-8317563/1250000000) (8317563/1250000000) pt164.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-508609781/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2000478227/10000000000) := imul_px (-508609781/2500000000) (-2000478227/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-96526131/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-7348633/100000000) := imul_px (-96526131/1250000000) (-7348633/100000000) hp19 hs19 (by norm_num)
  have hS19 : (-15859447/7812500) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-983410281/500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (29185596113/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (7461807681/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp129 rp130 h1 h2
  have hx20 : (3724905/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3740055/1048576) := imul_nn (3724905/1048576) (3740055/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3645/1024) (7575/1048576) (by norm_num) hx20
  have hc20 : (-573027533/625000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9109555063/10000000000) := cos_encl2 _ (3645/1024) (isub (-573027533/625000000) (-9109555063/10000000000) (imul_py (-9139117033/10000000000) (-4569439279/5000000000) pt165.1 hd20.1 (by norm_num)) (imul_nx (-5864699/2000000000) (5864699/2000000000) pt165.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1031288043/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3993002773/10000000000) := sin_encl2 _ (3645/1024) (iadd (-1031288043/2500000000) (-3993002773/10000000000) (imul_py (-63423913/156250000) (-4059024513/10000000000) pt165.2 hd20.1 (by norm_num)) (imul_nx (-3301087/500000000) (3301087/500000000) pt165.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1933614897/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-379768481/2000000000) := imul_px (-1933614897/10000000000) (-379768481/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-869990449/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-832321989/10000000000) := imul_px (-869990449/10000000000) (-832321989/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-22233707057/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-862681921/400000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (884862677/312500000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (5802981747/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp131 rp132 h1 h2
  have hx21 : (3785849/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3800967/1048576) := imul_nn (3785849/1048576) (3800967/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7409/2048) (7559/1048576) (by norm_num) hx21
  have hc21 : (-1115125823/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8854699357/10000000000) := cos_encl2 _ (7409/2048) (isub (-1115125823/1250000000) (-8854699357/10000000000) (imul_py (-4443984221/5000000000) (-8887737499/10000000000) pt166.1 hd21.1 (by norm_num)) (imul_nx (-16519071/5000000000) (16519071/5000000000) pt166.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-929417153/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1129705769/2500000000) := sin_encl2 _ (7409/2048) (iadd (-929417153/2000000000) (-1129705769/2500000000) (imul_py (-4583013963/10000000000) (-2291447439/5000000000) pt166.2 hd21.1 (by norm_num)) (imul_nx (-32035901/5000000000) (32035901/5000000000) pt166.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1834340483/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1799178699/10000000000) := imul_px (-1834340483/10000000000) (-1799178699/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-191107079/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-3672703/40000000) := imul_px (-191107079/2000000000) (-3672703/40000000) hp21 hs21 (by norm_num)
  have hS21 : (-1203402377/500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-5841556681/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (27360070269/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (5619346597/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp133 rp134 h1 h2
  have hx22 : (1921741/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1929523/524288) := imul_nn (1921741/524288) (1929523/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3761/1024) (3891/524288) (by norm_num) hx22
  have hc22 : (-8659298373/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4291931761/5000000000) := cos_encl2 _ (3761/1024) (isub (-8659298373/10000000000) (-4291931761/5000000000) (imul_py (-4310849833/5000000000) (-8621462229/10000000000) pt167.1 hd22.1 (by norm_num)) (imul_nx (-37598707/10000000000) (37598707/10000000000) pt167.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-160318039/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5002065949/10000000000) := sin_encl2 _ (3761/1024) (iadd (-160318039/312500000) (-5002065949/10000000000) (imul_py (-5066191359/10000000000) (-2533025919/5000000000) pt167.2 hd22.1 (by norm_num)) (imul_nx (-63985889/10000000000) (63985889/10000000000) pt167.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-869005431/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1702190403/10000000000) := imul_px (-869005431/5000000000) (-1702190403/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1029679703/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-49595783/500000000) := imul_px (-1029679703/10000000000) (-49595783/500000000) hp22 hs22 (by norm_num)
  have hS22 : (-12903029201/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-25068417127/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (13165195283/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (1084192693/400000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp135 rp136 h1 h2
  have hx23 : (1949565/524288) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (1957507/524288) := imul_nn (1949565/524288) (1957507/524288) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7631/2048) (3971/524288) (by norm_num) hx23
  have hc23 : (-4190886911/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1037244003/1250000000) := cos_encl2 _ (7631/2048) (isub (-4190886911/5000000000) (-1037244003/1250000000) (imul_py (-8339982533/10000000000) (-8339743313/10000000000) pt168.1 hd23.1 (by norm_num)) (imul_nx (-41791289/10000000000) (41791289/10000000000) pt168.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1116167707/2000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2727172427/5000000000) := sin_encl2 _ (7631/2048) (iadd (-1116167707/2000000000) (-2727172427/5000000000) (imul_py (-1379417707/2500000000) (-5517512561/10000000000) pt168.2 hd23.1 (by norm_num)) (imul_nx (-63167707/10000000000) (63167707/10000000000) pt168.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-13151221/80000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-401912193/2500000000) := imul_px (-13151221/80000000) (-401912193/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-1094560091/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1056727103/10000000000) := imul_px (-1094560091/10000000000) (-1056727103/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-27449961027/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-26676065899/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (1009433219/400000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (13024045111/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3218529/16777216) := rpow_mid 24 (by norm_num) rp137 rp138 h1 h2
  have hx24 : (987985/262144) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (991919/262144) := imul_nn (987985/262144) (991919/262144) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3867/1024) (1967/262144) (by norm_num) hx24
  have hc24 : (-4048274843/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4003665993/5000000000) := cos_encl2 _ (3867/1024) (isub (-4048274843/5000000000) (-4003665993/5000000000) (imul_py (-322082167/400000000) (-8051827497/10000000000) pt169.1 hd24.1 (by norm_num)) (imul_nx (-44495511/10000000000) (44495511/10000000000) pt169.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-5849979/9765625) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2934687113/5000000000) := sin_encl2 _ (3867/1024) (iadd (-5849979/9765625) (-2934687113/5000000000) (imul_py (-592995983/1000000000) (-1482448223/2500000000) pt169.2 hd24.1 (by norm_num)) (imul_nx (-30209333/5000000000) (30209333/5000000000) pt169.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-388309061/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-758583159/5000000000) := imul_px (-388309061/2500000000) (-758583159/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-229837977/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-139010361/1250000000) := imul_px (-229837977/2000000000) (-139010361/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (-29003197271/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-28193232217/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (2408664059/1000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (12468003667/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (787747/4194304) := rpow_mid 25 (by norm_num) rp139 rp140 h1 h2
  have hx25 : (4002351/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4018641/1048576) := imul_nn (4002351/1048576) (4018641/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7833/2048) (8145/1048576) (by norm_num) hx25
  have hc25 : (-7805137003/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3853421023/5000000000) := cos_encl2 _ (7833/2048) (isub (-7805137003/10000000000) (-3853421023/5000000000) (imul_py (-193902663/250000000) (-7755872529/10000000000) pt170.1 hd25.1 (by norm_num)) (imul_nx (-49030483/10000000000) (49030483/10000000000) pt170.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6372363191/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6251678897/10000000000) := sin_encl2 _ (7833/2048) (iadd (-6372363191/10000000000) (-6251678897/10000000000) (imul_py (-3156058129/5000000000) (-631192583/1000000000) pt170.2 hd25.1 (by norm_num)) (imul_nx (-60246933/10000000000) (60246933/10000000000) pt170.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-732955129/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-178670097/1250000000) := imul_px (-732955129/5000000000) (-178670097/1250000000) hp25 hc25 (by norm_num)
  have hi25 : (-239363193/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-579738403/5000000000) := imul_px (-239363193/2000000000) (-579738403/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-30469107529/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-29622592993/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (183118597/80000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (743016579/312500000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (385929/2097152) := rpow_mid 26 (by norm_num) rp141 rp142 h1 h2
  have hx26 : (4051591/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4067705/1048576) := imul_nn (4051591/1048576) (4067705/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7929/2048) (8057/1048576) (by norm_num) hx26
  have hc26 : (-60024439/80000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1850088717/2500000000) := cos_encl2 _ (7929/2048) (isub (-60024439/80000000) (-1850088717/2500000000) (imul_py (-7451814861/10000000000) (-3725797441/5000000000) pt171.1 hd26.1 (by norm_num)) (imul_nx (-25620007/5000000000) (25620007/5000000000) pt171.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1681468777/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6611162423/10000000000) := sin_encl2 _ (7929/2048) (iadd (-1681468777/2500000000) (-6611162423/10000000000) (imul_py (-1333723439/2000000000) (-416776271/625000000) pt171.2 hd26.1 (by norm_num)) (imul_nx (-57257913/10000000000) (57257913/10000000000) pt171.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-172593979/1250000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-336156913/2500000000) := imul_px (-172593979/1250000000) (-336156913/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (-618865551/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-60061659/500000000) := imul_px (-618865551/5000000000) (-60061659/500000000) hp26 hs26 (by norm_num)
  have hS26 : (-31849859361/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-6193444129/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (21652093523/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (5643824337/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3027485/16777216) := rpow_mid 27 (by norm_num) rp143 rp144 h1 h2
  have hx27 : (4098523/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4114981/1048576) := imul_nn (4098523/1048576) (4114981/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (8021/2048) (8229/1048576) (by norm_num) hx27
  have hc27 : (-899967317/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7089704029/10000000000) := cos_encl2 _ (8021/2048) (isub (-899967317/1250000000) (-7089704029/10000000000) (imul_py (-1786207823/2500000000) (-7144611273/10000000000) pt172.1 hd27.1 (by norm_num)) (imul_nx (-13726811/2500000000) (13726811/2500000000) pt172.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1763149451/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3470120069/5000000000) := sin_encl2 _ (8021/2048) (iadd (-1763149451/2500000000) (-3470120069/5000000000) (imul_py (-6996526697/10000000000) (-1399262249/2000000000) pt172.2 hd27.1 (by norm_num)) (imul_nx (-56071107/10000000000) (56071107/10000000000) pt172.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-324802107/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1262985121/10000000000) := imul_px (-324802107/2500000000) (-1262985121/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-318164141/2500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1236359091/10000000000) := imul_px (-318164141/2500000000) (-1236359091/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-33149067789/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-16115102883/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (20379436959/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (21338938257/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2932397/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2970821/16777216) := rpow_mid 28 (by norm_num) rp145 rp146 h1 h2
  have hx28 : (4143489/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4160127/1048576) := imul_nn (4143489/1048576) (4160127/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8109/2048) (8319/1048576) (by norm_num) hx28
  have hc28 : (-1723897109/2500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3389795189/5000000000) := cos_encl2 _ (8109/2048) (isub (-1723897109/2500000000) (-3389795189/5000000000) (imul_py (-6837697003/10000000000) (-6837481811/10000000000) pt173.1 hd28.1 (by norm_num)) (imul_nx (-57891433/10000000000) (57891433/10000000000) pt173.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3675613237/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3621250747/5000000000) := sin_encl2 _ (8109/2048) (iadd (-3675613237/5000000000) (-3621250747/5000000000) (imul_py (-7296978807/10000000000) (-7296749161/10000000000) pt173.2 hd28.1 (by norm_num)) (imul_nx (-54247667/10000000000) (54247667/10000000000) pt173.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-38157327/312500000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1184967189/10000000000) := imul_px (-38157327/312500000) (-1184967189/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-650858223/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-316469217/2500000000) := imul_px (-650858223/5000000000) (-316469217/2500000000) hp28 hs28 (by norm_num)
  have hS28 : (-34370102253/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-6683034591/2000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (19077720513/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (20073061389/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1439513/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1458575/8388608) := rpow_mid 29 (by norm_num) rp181 rp182 h1 h2
  have hx29 : (4187385/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4204295/1048576) := imul_nn (4187385/1048576) (4204295/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8195/2048) (8455/1048576) (by norm_num) hx29
  have hc29 : (-1317288749/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-404001911/625000000) := cos_encl2 _ (8195/2048) (isub (-1317288749/2000000000) (-404001911/625000000) (imul_py (-3262671613/5000000000) (-1305026219/2000000000) pt174.1 hd29.1 (by norm_num)) (imul_nx (-61100519/10000000000) (61100519/10000000000) pt174.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1526041519/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7524729443/10000000000) := sin_encl2 _ (8195/2048) (iadd (-1526041519/2000000000) (-7524729443/10000000000) (imul_py (-947198961/1250000000) (-151546907/200000000) pt174.2 hd29.1 (by norm_num)) (imul_nx (-52615907/10000000000) (52615907/10000000000) pt174.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-71576403/625000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-6932807/62500000) := imul_px (-71576403/625000000) (-6932807/62500000) hp29 hc29 (by norm_num)
  have hi29 : (-1326707607/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1291268569/10000000000) := imul_px (-1326707607/10000000000) (-1291268569/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-35515324701/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-1380976883/400000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (8875506453/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (939089641/500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (3290608979/2000000000) (3412800733/2000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (5262897967/2500000000) (22362072077/10000000000) hT hI29 (by norm_num)
  have e3 := icmul (-2075715687/625000000) (-201051403/62500000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (4293185771/10000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (3628925631/5000000000) := iadd (4293185771/10000000000) (3628925631/5000000000) (iadd (37504636763/10000000000) (19713037871/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-42285433473/10000000000) (-10235951701/2500000000) hT hS29 (by norm_num)
  have f2 := imul_py (-9024064519/10000000000) (-528716693/625000000) hM hI29 (by norm_num)
  have f3 := icmul (-38474520603/10000000000) (-37446788501/10000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (905205529/2500000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (3277389159/5000000000) := isub (905205529/2500000000) (3277389159/5000000000) (isub (-6765193277/2000000000) (-6383948457/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4293185771/10000000000)^2 ≤ PRe 29 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (905205529/2500000000)^2 ≤ PIm 29 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 29 σ t (133/256) (67/128) (381/320) (1458575/8388608) (4293185771/10000000000) (905205529/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (189/160) ≤ t) (h4 : t ≤ (759/640)) : ZC σ t := by
  refine ⟨24, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (759/640) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp183 rp184 h1 h2
  have hx2 : (858359/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (861961/1048576) := imul_nn (858359/1048576) (861961/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (105/128) (1801/1048576) (by norm_num) hx2
  have hc2 : (1361471053/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3416244247/5000000000) := cos_encl2 _ (105/128) (isub (1361471053/2000000000) (3416244247/5000000000) (imul_nn (6819916849/10000000000) (681992691/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-785099/625000000) (785099/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (114091647/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7325303567/10000000000) := sin_encl2 _ (105/128) (iadd (114091647/156250000) (7325303567/10000000000) (imul_nn (7313579093/10000000000) (3656794941/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2342737/2000000000) (2342737/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2361576537/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1188361619/2500000000) := imul_nn (2361576537/5000000000) (1188361619/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2533129733/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2548151999/5000000000) := imul_nn (2533129733/5000000000) (2548151999/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7361576537/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3688361619/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2533129733/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2548151999/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp185 rp186 h1 h2
  have hx3 : (1360737/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1366175/1048576) := imul_nn (1360737/1048576) (1366175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2663/2048) (2719/1048576) (by norm_num) hx3
  have hc3 : (1323584389/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2697152733/10000000000) := cos_encl2 _ (2663/2048) (isub (1323584389/5000000000) (2697152733/10000000000) (imul_nn (2672156263/10000000000) (20876291/78125000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4997497/2000000000) (4997497/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4814701849/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4821647081/5000000000) := sin_encl2 _ (2663/2048) (iadd (4814701849/5000000000) (4821647081/5000000000) (imul_nn (9636332731/10000000000) (9636365129/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6929033/10000000000) (6929033/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (370778573/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (758809081/5000000000) := imul_nn (370778573/2500000000) (758809081/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5395011593/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5426032489/10000000000) := imul_nn (5395011593/10000000000) (5426032489/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8103133683/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8135532319/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10461271059/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10522336487/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp187 rp188 h1 h2
  have hx4 : (1716719/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1723921/1048576) := imul_nn (1716719/1048576) (1723921/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (105/64) (3601/1048576) (by norm_num) hx4
  have hc4 : (-91497189/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-331728577/5000000000) := cos_encl2 _ (105/64) (isub (-91497189/1250000000) (-331728577/5000000000) (imul_py (-697719391/10000000000) (-27908611/400000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34258121/10000000000) (34258121/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4986587383/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4989012891/5000000000) := sin_encl2 _ (105/64) (iadd (4986587383/5000000000) (4989012891/5000000000) (imul_nn (9975570861/10000000000) (9975629687/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-479219/2000000000) (479219/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-354288523/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-9980911/312500000) := imul_px (-354288523/10000000000) (-9980911/312500000) hp4 hc4 (by norm_num)
  have hi4 : (4801099539/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (603689997/1250000000) := imul_nn (4801099539/10000000000) (603689997/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (15851978843/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7975837743/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7631185299/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15351856463/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp189 rp190 h1 h2
  have hx5 : (996607/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1000705/524288) := imul_nn (996607/524288) (1000705/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3901/2048) (2049/524288) (by norm_num) hx5
  have hc5 : (-828765609/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-324119337/1000000000) := cos_encl2 _ (3901/2048) (isub (-828765609/2500000000) (-324119337/1000000000) (imul_py (-3278140421/10000000000) (-655623077/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-7384403/2000000000) (7384403/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4717269523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4730117087/5000000000) := sin_encl2 _ (3901/2048) (iadd (4717269523/5000000000) (4730117087/5000000000) (imul_nn (1889470107/2000000000) (1889484537/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12811489/10000000000) (12811489/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-35691497/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1387098533/10000000000) := imul_px (-35691497/250000000) (-1387098533/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4037597817/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2037065221/5000000000) := imul_nn (4037597817/10000000000) (2037065221/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (14424318963/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14564576953/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3859993683/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3885197381/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp191 rp192 h1 h2
  have hx6 : (2219097/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2228135/1048576) := imul_nn (2219097/1048576) (2228135/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4343/2048) (4519/1048576) (by norm_num) hx6
  have hc6 : (-5261990241/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5188451399/10000000000) := cos_encl2 _ (4343/2048) (isub (-5261990241/10000000000) (-5188451399/10000000000) (imul_py (-5225245083/10000000000) (-5225196557/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18372579/5000000000) (18372579/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (340145779/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1068595207/1250000000) := sin_encl2 _ (4343/2048) (iadd (340145779/400000000) (1068595207/1250000000) (imul_nn (341046539/400000000) (266445083/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-22519/10000000) (22519/10000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-64370467/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2016900163/10000000000) := imul_px (-64370467/312500000) (-2016900163/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3305610983/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (418311517/1250000000) := imul_nn (3305610983/10000000000) (418311517/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (12364464019/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1254767679/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11302789699/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22772479041/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp193 rp194 h1 h2
  have hx7 : (2410263/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2419945/1048576) := imul_nn (2410263/1048576) (2419945/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4717/2048) (4841/1048576) (by norm_num) hx7
  have hc7 : (-840135629/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6652357883/10000000000) := cos_encl2 _ (4717/2048) (isub (-840135629/1250000000) (-6652357883/10000000000) (imul_py (-6686757089/10000000000) (-3343342913/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-34327943/10000000000) (34327943/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3702295703/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7466412653/10000000000) := sin_encl2 _ (4717/2048) (iadd (3702295703/5000000000) (7466412653/10000000000) (imul_nn (929432801/1250000000) (7435541651/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15435501/5000000000) (15435501/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-606769217/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-596016451/2500000000) := imul_px (-606769217/2500000000) (-596016451/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (331706319/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (84257031/312500000) := imul_nn (331706319/1250000000) (84257031/312500000) hp7 hs7 (by norm_num)
  have hS7 : (9937387151/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5081805493/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (505184599/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25468704033/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp195 rp196 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2586325/1048576) := imul_nn (2575659/1048576) (2586325/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5041/2048) (5333/1048576) (by norm_num) hx8
  have hc8 : (-3903332233/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-309703623/400000000) := cos_encl2 _ (5041/2048) (isub (-3903332233/5000000000) (-309703623/400000000) (imul_py (-3887338899/5000000000) (-7774577243/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-7996667/2500000000) (7996667/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6249604779/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1582192323/2500000000) := sin_encl2 _ (5041/2048) (iadd (6249604779/10000000000) (1582192323/2500000000) (imul_nn (1572286591/2500000000) (6289227707/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7908317/2000000000) (7908317/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-657195473/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-517222297/2000000000) := imul_px (-657195473/2500000000) (-517222297/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (2087437601/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (426224393/2000000000) := imul_nn (2087437601/10000000000) (426224393/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (7308605259/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7577499501/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27346667551/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13799912999/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp197 rp198 h1 h2
  have hx9 : (2721475/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2732349/1048576) := imul_nn (2721475/1048576) (2732349/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2663/1024) (5437/1048576) (by norm_num) hx9
  have hc9 : (-8598609943/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8545087983/10000000000) := cos_encl2 _ (2663/1024) (isub (-8598609943/10000000000) (-8545087983/10000000000) (imul_py (-8571906579/10000000000) (-8571791347/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6675841/2500000000) (6675841/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5105476343/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5194438429/10000000000) := sin_encl2 _ (2663/1024) (iadd (5105476343/10000000000) (5194438429/10000000000) (imul_nn (514992277/1000000000) (2574996001/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44446427/10000000000) (44446427/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2722338571/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2682269959/10000000000) := imul_px (-2722338571/10000000000) (-2682269959/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (400647303/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1644570481/10000000000) := imul_nn (400647303/2500000000) (1644570481/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (71660417/156250000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2447614771/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28949256763/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29244396479/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp199 rp200 h1 h2
  have hx10 : (1425787/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1431685/524288) := imul_nn (1425787/524288) (1431685/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5581/2048) (2949/524288) (by norm_num) hx10
  have hc10 : (-458394037/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2280556299/2500000000) := cos_encl2 _ (5581/2048) (isub (-458394037/500000000) (-2280556299/2500000000) (imul_py (-4572562651/5000000000) (-4572490317/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11377719/5000000000) (11377719/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1997036261/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (819402999/2000000000) := sin_encl2 _ (5581/2048) (iadd (1997036261/5000000000) (819402999/2000000000) (imul_nn (4045511759/10000000000) (2022787879/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-51439237/10000000000) (51439237/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1373414679/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2708674427/10000000000) := imul_px (-1373414679/5000000000) (-2708674427/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1185965251/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1227524811/10000000000) := imul_nn (1185965251/10000000000) (1227524811/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (183943733/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (437311023/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15067611007/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3047192129/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp201 rp202 h1 h2
  have hx11 : (2969595/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2981893/1048576) := imul_nn (2969595/1048576) (2981893/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1453/512) (6149/1048576) (by norm_num) hx11
  have hc11 : (-1194987027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-952465813/1000000000) := cos_encl2 _ (1453/512) (isub (-1194987027/1250000000) (-952465813/1000000000) (imul_py (-954235921/1000000000) (-149096799/156250000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8768503/5000000000) (8768503/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1467269691/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3046506329/10000000000) := sin_encl2 _ (1453/512) (iadd (1467269691/5000000000) (3046506329/10000000000) (imul_nn (598099429/2000000000) (1495274283/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55957763/10000000000) (55957763/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1362446309/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2689535349/10000000000) := imul_px (-1362446309/5000000000) (-2689535349/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (414321821/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (43417849/500000000) := imul_nn (414321821/5000000000) (43417849/500000000) hp11 hs11 (by norm_num)
  have hS11 : (-110681911/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-251490117/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3870483207/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3134027827/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp203 rp204 h1 h2
  have hx12 : (3077457/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3090095/1048576) := imul_nn (3077457/1048576) (3090095/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6023/2048) (6319/1048576) (by norm_num) hx12
  have hc12 : (-9811335349/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2446783257/2500000000) := cos_encl2 _ (6023/2048) (isub (-9811335349/10000000000) (-2446783257/2500000000) (imul_py (-9799323157/10000000000) (-489957261/500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-375381/312500000) (375381/312500000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (241776959/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (513089641/2500000000) := sin_encl2 _ (6023/2048) (iadd (241776959/1250000000) (513089641/2500000000) (imul_nn (99663451/500000000) (15572697/78125000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-14763337/2500000000) (14763337/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2672048891/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-105588301/400000000) := imul_px (-2672048891/10000000000) (-105588301/400000000) hp12 hc12 (by norm_num)
  have hi12 : (521681237/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (55894557/1000000000) := imul_nn (521681237/10000000000) (55894557/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-3557504179/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3142687759/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31485546893/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (199370149/62500000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp205 rp206 h1 h2
  have hx13 : (24817/8192) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (24919/8192) := imul_nn (24817/8192) (24919/8192) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6217/2048) (51/8192) (by norm_num) hx13
  have hc13 : (-9950511017/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1987430239/2000000000) := cos_encl2 _ (6217/2048) (isub (-9950511017/10000000000) (-1987430239/2000000000) (imul_py (-4971963729/5000000000) (-4971867377/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-6583559/10000000000) (6583559/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (124446619/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1119406997/10000000000) := sin_encl2 _ (6217/2048) (iadd (124446619/1250000000) (1119406997/10000000000) (imul_nn (1057479727/10000000000) (528750111/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2476271/400000000) (2476271/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2598758651/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2569393069/10000000000) := imul_px (-2598758651/10000000000) (-2569393069/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (64354919/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (292353691/10000000000) := imul_nn (64354919/2500000000) (292353691/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-615626283/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1428020207/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (31742966569/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (32191577531/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp207 rp208 h1 h2
  have hx14 : (3268739/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3281789/1048576) := imul_nn (3268739/1048576) (3281789/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6397/2048) (6525/1048576) (by norm_num) hx14
  have hc14 : (-9999493287/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-999705249/1000000000) := cos_encl2 _ (6397/2048) (isub (-9999493287/10000000000) (-999705249/1000000000) (imul_py (-9998369679/10000000000) (-4999088049/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-140451/1250000000) (140451/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (118344559/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (121391133/5000000000) := sin_encl2 _ (6397/2048) (iadd (118344559/10000000000) (121391133/5000000000) (imul_nn (705319/39062500) (180565161/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-12443421/2000000000) (12443421/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1256093211/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-497162387/2000000000) := imul_px (-1256093211/5000000000) (-497162387/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (5885381/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (30497261/5000000000) := imul_nn (5885381/2000000000) (30497261/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2167112313/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-8197892763/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (15886196737/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32252572053/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp209 rp210 h1 h2
  have hx15 : (104811/32768) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (105237/32768) := imul_nn (104811/32768) (105237/32768) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1641/512) (213/32768) (by norm_num) hx15
  have hc15 : (-9983978683/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9975519961/10000000000) := cos_encl2 _ (1641/512) (isub (-9983978683/10000000000) (-9975519961/10000000000) (imul_py (-9979854743/10000000000) (-9979643901/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-206197/500000000) (206197/500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-136582/1953125) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-569543449/10000000000) := sin_encl2 _ (1641/512) (iadd (-136582/1953125) (-569543449/10000000000) (imul_py (-634428347/10000000000) (-317207471/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64871493/10000000000) (64871493/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-604830473/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1195916673/5000000000) := imul_px (-604830473/2500000000) (-1195916673/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-16945463/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-136559599/10000000000) := imul_px (-16945463/1000000000) (-136559599/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1385971393/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10589726109/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (7900734711/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (16058006227/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp211 rp212 h1 h2
  have hx16 : (858553/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (862023/262144) := imul_nn (858553/262144) (862023/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6721/2048) (1735/262144) (by norm_num) hx16
  have hc16 : (-9911201849/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4946247281/5000000000) := cos_encl2 _ (6721/2048) (isub (-9911201849/10000000000) (-4946247281/5000000000) (imul_py (-2475489161/2500000000) (-9901739767/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1849041/2000000000) (1849041/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1462409259/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1331306467/10000000000) := sin_encl2 _ (6721/2048) (iadd (-1462409259/10000000000) (-1331306467/10000000000) (imul_py (-1396873161/10000000000) (-279368513/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-32768049/5000000000) (32768049/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-9287633/40000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-573139651/2500000000) := imul_px (-9287633/40000000) (-573139651/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (-4282503/125000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-154263319/5000000000) := imul_px (-4282503/125000000) (-154263319/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-6704839697/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12882284713/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (7815084651/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3975935727/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp213 rp214 h1 h2
  have hx17 : (438663/131072) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (440441/131072) := imul_nn (438663/131072) (440441/131072) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1717/512) (889/131072) (by norm_num) hx17
  have hc17 : (-9790548837/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-488089559/500000000) := cos_encl2 _ (1717/512) (isub (-9790548837/10000000000) (-488089559/500000000) (imul_py (-9776282443/10000000000) (-4888028787/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-7133197/5000000000) (7133197/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1084855167/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2037046059/10000000000) := sin_encl2 _ (1717/512) (iadd (-1084855167/5000000000) (-2037046059/10000000000) (imul_py (-525850597/2500000000) (-420670801/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33153973/5000000000) (33153973/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-555500139/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-547771871/2500000000) := imul_px (-555500139/2500000000) (-547771871/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-492423627/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-228613071/5000000000) := imul_px (-492423627/10000000000) (-228613071/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-312633599/200000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-15073372197/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (30767914977/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (15675129837/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp215 rp216 h1 h2
  have hx18 : (1789917/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1797155/524288) := imul_nn (1789917/524288) (1797155/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3503/1024) (3619/524288) (by norm_num) hx18
  have hc18 : (-4815750251/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9593211639/10000000000) := cos_encl2 _ (3503/1024) (isub (-4815750251/5000000000) (-9593211639/10000000000) (imul_py (-9612470573/10000000000) (-300382549/312500000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-19029929/10000000000) (19029929/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2823235969/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2690466389/10000000000) := sin_encl2 _ (3503/1024) (iadd (-2823235969/10000000000) (-2690466389/10000000000) (imul_py (-2756884019/10000000000) (-2756818339/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-1327039/200000000) (1327039/200000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-530368249/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-52232841/250000000) := imul_px (-530368249/2500000000) (-52232841/250000000) hp18 hc18 (by norm_num)
  have hi18 : (-310928649/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-29297947/500000000) := imul_px (-310928649/5000000000) (-29297947/500000000) hp18 hs18 (by norm_num)
  have hS18 : (-8876576473/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-17162685837/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (30146057679/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (15382150367/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp217 rp218 h1 h2
  have hx19 : (3646743/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3661545/1048576) := imul_nn (3646743/1048576) (3661545/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7137/2048) (7401/1048576) (by norm_num) hx19
  have hc19 : (-4720172317/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-293518721/312500000) := cos_encl2 _ (7137/2048) (isub (-4720172317/5000000000) (-293518721/312500000) (imul_py (-9416589131/10000000000) (-376654183/400000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-23755503/10000000000) (23755503/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-429018833/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-65982791/200000000) := sin_encl2 _ (7137/2048) (iadd (-429018833/1250000000) (-65982791/200000000) (imul_py (-134627481/400000000) (-3365603189/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-66463639/10000000000) (66463639/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1010672749/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-994060317/5000000000) := imul_px (-1010672749/5000000000) (-994060317/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-734884431/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-698325071/10000000000) := imul_px (-734884431/10000000000) (-698325071/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-4943624611/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19150806471/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (229774791/78125000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (30065975663/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp219 rp220 h1 h2
  have hx20 : (3710605/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3725683/1048576) := imul_nn (3710605/1048576) (3725683/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3631/1024) (7539/1048576) (by norm_num) hx20
  have hc20 : (-1844408037/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9165236387/10000000000) := cos_encl2 _ (3631/1024) (isub (-1844408037/2000000000) (-9165236387/10000000000) (imul_py (-9193757099/10000000000) (-9193519473/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-14141543/5000000000) (14141543/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3999906921/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3867603601/10000000000) := sin_encl2 _ (3631/1024) (iadd (-3999906921/10000000000) (-3867603601/10000000000) (imul_py (-3933806099/10000000000) (-3933704423/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-33050411/5000000000) (33050411/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1922292131/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1888223071/10000000000) := imul_px (-1922292131/10000000000) (-1888223071/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-416881159/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-159360829/2000000000) := imul_px (-416881159/5000000000) (-159360829/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-867871623/400000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-10519514771/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2857741093/1000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (14634585759/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp221 rp222 h1 h2
  have hx21 : (1885519/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1893041/524288) := imul_nn (1885519/524288) (1893041/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1845/512) (3761/524288) (by norm_num) hx21
  have hc21 : (-4491970877/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-35679083/40000000) := cos_encl2 _ (1845/512) (isub (-4491970877/5000000000) (-35679083/40000000) (imul_py (-8951971419/10000000000) (-1790348217/2000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-6394067/2000000000) (6394067/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-904184199/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4392371703/10000000000) := sin_encl2 _ (1845/512) (iadd (-904184199/2000000000) (-4392371703/10000000000) (imul_py (-891340737/2000000000) (-4456589013/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-6421731/1000000000) (6421731/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-456360507/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1790974079/10000000000) := imul_px (-456360507/2500000000) (-1790974079/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-229650843/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-881931171/10000000000) := imul_px (-229650843/2500000000) (-881931171/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-23522232603/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-22830003621/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (13829403779/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (28387240347/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp223 rp224 h1 h2
  have hx22 : (3828659/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3844173/1048576) := imul_nn (3828659/1048576) (3844173/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7493/2048) (7757/1048576) (by norm_num) hx22
  have hc22 : (-8729142029/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-865576207/1000000000) := cos_encl2 _ (7493/2048) (isub (-8729142029/10000000000) (-865576207/1000000000) (imul_py (-271642843/312500000) (-8692333123/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-36571053/10000000000) (36571053/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1001581507/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2439581519/5000000000) := sin_encl2 _ (7493/2048) (iadd (-1001581507/2000000000) (-2439581519/5000000000) (imul_py (-2471801461/5000000000) (-4943467651/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-64304613/10000000000) (64304613/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1731001907/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1695847141/10000000000) := imul_px (-1731001907/10000000000) (-1695847141/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-993075547/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-3734107/39062500) := imul_px (-993075547/10000000000) (-3734107/39062500) hp22 hs22 (by norm_num)
  have hS22 : (-2525323451/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-12262925381/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (26665732011/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (5486261791/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (401357/2097152) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1625215/8388608) := rpow_mid 23 (by norm_num) rp225 rp226 h1 h2
  have hx23 : (3883269/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3899131/1048576) := imul_nn (3883269/1048576) (3899131/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (475/128) (7931/1048576) (by norm_num) hx23
  have hc23 : (-4231658599/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-838152861/1000000000) := cos_encl2 _ (475/128) (isub (-4231658599/5000000000) (-838152861/1000000000) (imul_py (-2105635841/2500000000) (-2105575611/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-20386917/5000000000) (20386917/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-272725413/500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-665868089/1250000000) := sin_encl2 _ (475/128) (iadd (-272725413/500000000) (-665868089/1250000000) (imul_py (-2695401793/5000000000) (-2695324693/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-31852337/5000000000) (31852337/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-327937843/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-401018283/2500000000) := imul_px (-327937843/2000000000) (-401018283/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-264190097/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-509740483/5000000000) := imul_px (-264190097/2500000000) (-509740483/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-1075716949/400000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-13064961947/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (25608971623/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (26411827989/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (784899/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (794705/4194304) := rpow_mid 24 (by norm_num) rp227 rp228 h1 h2
  have hx24 : (1968217/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1976231/524288) := imul_nn (1968217/524288) (1976231/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (963/256) (4007/524288) (by norm_num) hx24
  have hc24 : (-8182466723/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8093399273/10000000000) := cos_encl2 _ (963/256) (isub (-8182466723/10000000000) (-8093399273/10000000000) (imul_py (-4069025919/5000000000) (-4068907079/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-8882977/2000000000) (8882977/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2936787447/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5749011041/10000000000) := sin_encl2 _ (963/256) (iadd (-2936787447/5000000000) (-5749011041/10000000000) (imul_py (-5811377831/10000000000) (-726401013/1250000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-62197063/10000000000) (62197063/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-155035191/1000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1514554261/10000000000) := imul_px (-155035191/1000000000) (-1514554261/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1112880549/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1075838331/10000000000) := imul_px (-1112880549/10000000000) (-1075838331/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-5688655127/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-5528895631/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (12248045537/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (12667994829/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_nx (13066335377/10000000000) (2710999709/2000000000) hM hS24 (by norm_num)
  have e2 := imul_nn (28936007581/10000000000) (7511725059/2500000000) hT hI24 (by norm_num)
  have e3 := icmul (-465105573/125000000) (-4543662783/1250000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (2396948559/5000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (7252596517/10000000000) := iadd (2396948559/5000000000) (7252596517/10000000000) (iadd (21001171479/5000000000) (43601898781/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-33731947199/10000000000) (-1632751991/500000000) hT hS24 (by norm_num)
  have f2 := imul_py (-3018545643/2500000000) (-5789115273/5000000000) hM hI24 (by norm_num)
  have f3 := icmul (-3338641647/1250000000) (-3227514993/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (3666403291/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (766034491/1250000000) := isub (3666403291/10000000000) (766034491/1250000000) (isub (-22153716653/10000000000) (-643151789/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2396948559/5000000000)^2 ≤ PRe 24 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3666403291/10000000000)^2 ≤ PIm 24 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 24 σ t (67/128) (135/256) (759/640) (794705/4194304) (2396948559/5000000000) (3666403291/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (189/160) ≤ t) (h4 : t ≤ (759/640)) : ZC σ t := by
  refine ⟨21, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (759/640) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp229 rp230 h1 h2
  have hx2 : (858359/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (861961/1048576) := imul_nn (858359/1048576) (861961/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (105/128) (1801/1048576) (by norm_num) hx2
  have hc2 : (1361471053/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3416244247/5000000000) := cos_encl2 _ (105/128) (isub (1361471053/2000000000) (3416244247/5000000000) (imul_nn (6819916849/10000000000) (681992691/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-785099/625000000) (785099/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (114091647/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7325303567/10000000000) := sin_encl2 _ (105/128) (iadd (114091647/156250000) (7325303567/10000000000) (imul_nn (7313579093/10000000000) (3656794941/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2342737/2000000000) (2342737/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4710382093/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4740593321/10000000000) := imul_nn (4710382093/10000000000) (4740593321/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1263140189/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5082523767/10000000000) := imul_nn (1263140189/2500000000) (5082523767/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14710382093/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14740593321/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1263140189/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5082523767/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp231 rp232 h1 h2
  have hx3 : (1360737/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1366175/1048576) := imul_nn (1360737/1048576) (1366175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2663/2048) (2719/1048576) (by norm_num) hx3
  have hc3 : (1323584389/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2697152733/10000000000) := cos_encl2 _ (2663/2048) (isub (1323584389/5000000000) (2697152733/10000000000) (imul_nn (2672156263/10000000000) (20876291/78125000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4997497/2000000000) (4997497/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4814701849/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4821647081/5000000000) := sin_encl2 _ (2663/2048) (iadd (4814701849/5000000000) (4821647081/5000000000) (imul_nn (9636332731/10000000000) (9636365129/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6929033/10000000000) (6929033/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (369190797/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (377779831/2500000000) := imul_nn (369190797/2500000000) (377779831/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5371908669/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (844187/1562500) := imul_nn (5371908669/10000000000) (844187/1562500) hp3 hs3 (by norm_num)
  have hS3 : (16187145281/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3250342529/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (416978777/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10485320567/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp233 rp234 h1 h2
  have hx4 : (1716719/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1723921/1048576) := imul_nn (1716719/1048576) (1723921/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (105/64) (3601/1048576) (by norm_num) hx4
  have hc4 : (-91497189/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-331728577/5000000000) := cos_encl2 _ (105/64) (isub (-91497189/1250000000) (-331728577/5000000000) (imul_py (-697719391/10000000000) (-27908611/400000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34258121/10000000000) (34258121/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4986587383/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4989012891/5000000000) := sin_encl2 _ (105/64) (iadd (4986587383/5000000000) (4989012891/5000000000) (imul_nn (9975570861/10000000000) (9975629687/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-479219/2000000000) (479219/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-176187581/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-317664273/10000000000) := imul_px (-176187581/5000000000) (-317664273/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2387585463/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4803437799/10000000000) := imul_nn (2387585463/5000000000) (4803437799/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15834770119/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3983512093/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15199640351/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7644379183/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp235 rp236 h1 h2
  have hx5 : (996607/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1000705/524288) := imul_nn (996607/524288) (1000705/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3901/2048) (2049/524288) (by norm_num) hx5
  have hc5 : (-828765609/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-324119337/1000000000) := cos_encl2 _ (3901/2048) (isub (-828765609/2500000000) (-324119337/1000000000) (imul_py (-3278140421/10000000000) (-655623077/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-7384403/2000000000) (7384403/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4717269523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4730117087/5000000000) := sin_encl2 _ (3901/2048) (iadd (4717269523/5000000000) (4730117087/5000000000) (imul_nn (1889470107/2000000000) (1889484537/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12811489/10000000000) (12811489/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1418712469/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-689202681/5000000000) := imul_px (-1418712469/10000000000) (-689202681/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (125384173/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (253037319/625000000) := imul_nn (125384173/312500000) (253037319/625000000) hp5 hs5 (by norm_num)
  have hS5 : (288321153/200000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1455564301/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19211933887/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1933735547/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp237 rp238 h1 h2
  have hx6 : (2219097/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2228135/1048576) := imul_nn (2219097/1048576) (2228135/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4343/2048) (4519/1048576) (by norm_num) hx6
  have hc6 : (-5261990241/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5188451399/10000000000) := cos_encl2 _ (4343/2048) (isub (-5261990241/10000000000) (-5188451399/10000000000) (imul_py (-5225245083/10000000000) (-5225196557/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18372579/5000000000) (18372579/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (340145779/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1068595207/1250000000) := sin_encl2 _ (4343/2048) (iadd (340145779/400000000) (1068595207/1250000000) (imul_nn (341046539/400000000) (266445083/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-22519/10000000) (22519/10000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1022744197/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-500708261/2500000000) := imul_px (-1022744197/5000000000) (-500708261/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (410319449/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3323151877/10000000000) := imul_nn (410319449/1250000000) (3323151877/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1546321157/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6276404983/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22494489479/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22660507347/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp239 rp240 h1 h2
  have hx7 : (2410263/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2419945/1048576) := imul_nn (2410263/1048576) (2419945/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4717/2048) (4841/1048576) (by norm_num) hx7
  have hc7 : (-840135629/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6652357883/10000000000) := cos_encl2 _ (4717/2048) (isub (-840135629/1250000000) (-6652357883/10000000000) (imul_py (-6686757089/10000000000) (-3343342913/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-34327943/10000000000) (34327943/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3702295703/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7466412653/10000000000) := sin_encl2 _ (4717/2048) (iadd (3702295703/5000000000) (7466412653/10000000000) (imul_nn (929432801/1250000000) (7435541651/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15435501/5000000000) (15435501/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-120434909/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2366012639/10000000000) := imul_px (-120434909/500000000) (-2366012639/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (105342239/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2675808219/10000000000) := imul_nn (105342239/400000000) (2675808219/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2490467769/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10186797327/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12564022727/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12668157783/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp241 rp242 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2586325/1048576) := imul_nn (2575659/1048576) (2586325/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5041/2048) (5333/1048576) (by norm_num) hx8
  have hc8 : (-3903332233/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-309703623/400000000) := cos_encl2 _ (5041/2048) (isub (-3903332233/5000000000) (-309703623/400000000) (imul_py (-3887338899/5000000000) (-7774577243/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-7996667/2500000000) (7996667/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6249604779/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1582192323/2500000000) := sin_encl2 _ (5041/2048) (iadd (6249604779/10000000000) (1582192323/2500000000) (imul_nn (1572286591/2500000000) (6289227707/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7908317/2000000000) (7908317/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-521503041/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2565190099/10000000000) := imul_px (-521503041/2000000000) (-2565190099/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2070550437/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2113881317/10000000000) := imul_nn (2070550437/10000000000) (2113881317/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7354355871/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1905401807/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27198595891/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27450196883/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp243 rp244 h1 h2
  have hx9 : (2721475/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2732349/1048576) := imul_nn (2721475/1048576) (2732349/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2663/1024) (5437/1048576) (by norm_num) hx9
  have hc9 : (-8598609943/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8545087983/10000000000) := cos_encl2 _ (2663/1024) (isub (-8598609943/10000000000) (-8545087983/10000000000) (imul_py (-8571906579/10000000000) (-8571791347/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6675841/2500000000) (6675841/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5105476343/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5194438429/10000000000) := sin_encl2 _ (2663/1024) (iadd (5105476343/10000000000) (5194438429/10000000000) (imul_nn (514992277/1000000000) (2574996001/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44446427/10000000000) (44446427/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1349536429/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1329673341/5000000000) := imul_px (-1349536429/5000000000) (-1329673341/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1588893127/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (326103123/2000000000) := imul_nn (1588893127/10000000000) (326103123/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (4655283013/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2481130273/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14393744509/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14540356249/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp245 rp246 h1 h2
  have hx10 : (1425787/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1431685/524288) := imul_nn (1425787/524288) (1431685/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5581/2048) (2949/524288) (by norm_num) hx10
  have hc10 : (-458394037/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2280556299/2500000000) := cos_encl2 _ (5581/2048) (isub (-458394037/500000000) (-2280556299/2500000000) (imul_py (-4572562651/5000000000) (-4572490317/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11377719/5000000000) (11377719/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1997036261/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (819402999/2000000000) := sin_encl2 _ (5581/2048) (iadd (1997036261/5000000000) (819402999/2000000000) (imul_nn (4045511759/10000000000) (2022787879/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-51439237/10000000000) (51439237/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2722233721/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2684420397/10000000000) := imul_px (-2722233721/10000000000) (-2684420397/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1175345873/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (608266659/5000000000) := imul_nn (1175345873/10000000000) (608266659/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (483262323/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2277840149/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (29962834891/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3787155727/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp247 rp248 h1 h2
  have hx11 : (2969595/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2981893/1048576) := imul_nn (2969595/1048576) (2981893/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1453/512) (6149/1048576) (by norm_num) hx11
  have hc11 : (-1194987027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-952465813/1000000000) := cos_encl2 _ (1453/512) (isub (-1194987027/1250000000) (-952465813/1000000000) (imul_py (-954235921/1000000000) (-149096799/156250000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8768503/5000000000) (8768503/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1467269691/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3046506329/10000000000) := sin_encl2 _ (1453/512) (iadd (1467269691/5000000000) (3046506329/10000000000) (imul_nn (598099429/2000000000) (1495274283/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55957763/10000000000) (55957763/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2699488591/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2664460563/10000000000) := imul_px (-2699488591/10000000000) (-2664460563/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (20522953/250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (172052267/2000000000) := imul_nn (20522953/250000000) (172052267/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (-766439299/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-193310207/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30783753011/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31157507151/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp249 rp250 h1 h2
  have hx12 : (3077457/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3090095/1048576) := imul_nn (3077457/1048576) (3090095/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6023/2048) (6319/1048576) (by norm_num) hx12
  have hc12 : (-9811335349/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2446783257/2500000000) := cos_encl2 _ (6023/2048) (isub (-9811335349/10000000000) (-2446783257/2500000000) (imul_py (-9799323157/10000000000) (-489957261/500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-375381/312500000) (375381/312500000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (241776959/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (513089641/2500000000) := sin_encl2 _ (6023/2048) (iadd (241776959/1250000000) (513089641/2500000000) (imul_nn (99663451/500000000) (15572697/78125000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-14763337/2500000000) (14763337/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2646238107/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1307104169/5000000000) := imul_px (-2646238107/10000000000) (-1307104169/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (32290117/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (553546409/10000000000) := imul_nn (32290117/625000000) (553546409/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1706338703/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-187551797/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31300394883/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (792776339/250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp251 rp252 h1 h2
  have hx13 : (24817/8192) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (24919/8192) := imul_nn (24817/8192) (24919/8192) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6217/2048) (51/8192) (by norm_num) hx13
  have hc13 : (-9950511017/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1987430239/2000000000) := cos_encl2 _ (6217/2048) (isub (-9950511017/10000000000) (-1987430239/2000000000) (imul_py (-4971963729/5000000000) (-4971867377/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-6583559/10000000000) (6583559/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (124446619/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1119406997/10000000000) := sin_encl2 _ (6217/2048) (iadd (124446619/1250000000) (1119406997/10000000000) (imul_nn (1057479727/10000000000) (528750111/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2476271/400000000) (2476271/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2572850409/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2543778447/10000000000) := imul_px (-2572850409/10000000000) (-2543778447/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (10194137/400000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (7235977/250000000) := imul_nn (10194137/400000000) (7235977/250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1197105563/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5544607199/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7888812077/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (200003079/62500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4171735/16777216) := rpow_mid 14 (by norm_num) rp253 rp254 h1 h2
  have hx14 : (3268739/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3281789/1048576) := imul_nn (3268739/1048576) (3281789/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6397/2048) (6525/1048576) (by norm_num) hx14
  have hc14 : (-9999493287/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-999705249/1000000000) := cos_encl2 _ (6397/2048) (isub (-9999493287/10000000000) (-999705249/1000000000) (imul_py (-9998369679/10000000000) (-4999088049/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-140451/1250000000) (140451/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (118344559/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (121391133/5000000000) := sin_encl2 _ (6397/2048) (iadd (118344559/10000000000) (121391133/5000000000) (imul_nn (705319/39062500) (180565161/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-12443421/2000000000) (12443421/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-310802729/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-492063521/2000000000) := imul_px (-310802729/1250000000) (-492063521/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (1820319/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (15092243/2500000000) := imul_nn (1820319/625000000) (15092243/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-8471949647/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2001231201/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (7896093353/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8015215403/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4022683/16777216) := rpow_mid 15 (by norm_num) rp255 rp256 h1 h2
  have hx15 : (104811/32768) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (105237/32768) := imul_nn (104811/32768) (105237/32768) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1641/512) (213/32768) (by norm_num) hx15
  have hc15 : (-9983978683/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9975519961/10000000000) := cos_encl2 _ (1641/512) (isub (-9983978683/10000000000) (-9975519961/10000000000) (imul_py (-9979854743/10000000000) (-9979643901/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-206197/500000000) (206197/500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-136582/1953125) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-569543449/10000000000) := sin_encl2 _ (1641/512) (iadd (-136582/1953125) (-569543449/10000000000) (imul_py (-634428347/10000000000) (-317207471/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64871493/10000000000) (64871493/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-299233059/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2366665059/10000000000) := imul_px (-299233059/1250000000) (-2366665059/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-167671537/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-67561319/5000000000) := imul_px (-167671537/10000000000) (-67561319/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-10865814119/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10371589863/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (50266723/16000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (15962869487/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 16 (by norm_num) rp257 rp258 h1 h2
  have hx16 : (858553/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (862023/262144) := imul_nn (858553/262144) (862023/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6721/2048) (1735/262144) (by norm_num) hx16
  have hc16 : (-9911201849/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4946247281/5000000000) := cos_encl2 _ (6721/2048) (isub (-9911201849/10000000000) (-4946247281/5000000000) (imul_py (-2475489161/2500000000) (-9901739767/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1849041/2000000000) (1849041/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1462409259/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1331306467/10000000000) := sin_encl2 _ (6721/2048) (iadd (-1462409259/10000000000) (-1331306467/10000000000) (imul_py (-1396873161/10000000000) (-279368513/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-32768049/5000000000) (32768049/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1148448461/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-226786277/1000000000) := imul_px (-1148448461/5000000000) (-226786277/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (-338909789/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-4768799/156250000) := imul_px (-338909789/10000000000) (-4768799/156250000) hp16 hs16 (by norm_num)
  have hS16 : (-13162711041/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12639452633/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15538896043/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (15810267919/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3765743/16777216) := rpow_mid 17 (by norm_num) rp259 rp260 h1 h2
  have hx17 : (438663/131072) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (440441/131072) := imul_nn (438663/131072) (440441/131072) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1717/512) (889/131072) (by norm_num) hx17
  have hc17 : (-9790548837/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-488089559/500000000) := cos_encl2 _ (1717/512) (isub (-9790548837/10000000000) (-488089559/500000000) (imul_py (-9776282443/10000000000) (-4888028787/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-7133197/5000000000) (7133197/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1084855167/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2037046059/10000000000) := sin_encl2 _ (1717/512) (iadd (-1084855167/5000000000) (-2037046059/10000000000) (imul_py (-525850597/2500000000) (-420670801/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33153973/5000000000) (33153973/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-8584161/39062500) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1083485813/5000000000) := imul_px (-8584161/39062500) (-1083485813/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-487004013/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-90438751/2000000000) := imul_px (-487004013/10000000000) (-90438751/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-15360256257/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-14806424259/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (30590788073/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (31168342083/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3653929/16777216) := rpow_mid 18 (by norm_num) rp261 rp262 h1 h2
  have hx18 : (1789917/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1797155/524288) := imul_nn (1789917/524288) (1797155/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3503/1024) (3619/524288) (by norm_num) hx18
  have hc18 : (-4815750251/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9593211639/10000000000) := cos_encl2 _ (3503/1024) (isub (-4815750251/5000000000) (-9593211639/10000000000) (imul_py (-9612470573/10000000000) (-300382549/312500000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-19029929/10000000000) (19029929/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2823235969/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2690466389/10000000000) := sin_encl2 _ (3503/1024) (iadd (-2823235969/10000000000) (-2690466389/10000000000) (imul_py (-2756884019/10000000000) (-2756818339/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-1327039/200000000) (1327039/200000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-524413869/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-206585669/1000000000) := imul_px (-524413869/2500000000) (-206585669/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (-614875781/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-115876063/2000000000) := imul_px (-614875781/10000000000) (-115876063/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (-17457911733/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16872280949/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (7493978073/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3823620221/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3551219/16777216) := rpow_mid 19 (by norm_num) rp263 rp264 h1 h2
  have hx19 : (3646743/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3661545/1048576) := imul_nn (3646743/1048576) (3661545/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7137/2048) (7401/1048576) (by norm_num) hx19
  have hc19 : (-4720172317/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-293518721/312500000) := cos_encl2 _ (7137/2048) (isub (-4720172317/5000000000) (-293518721/312500000) (imul_py (-9416589131/10000000000) (-376654183/400000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-23755503/10000000000) (23755503/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-429018833/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-65982791/200000000) := sin_encl2 _ (7137/2048) (iadd (-429018833/1250000000) (-65982791/200000000) (imul_py (-134627481/400000000) (-3365603189/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-66463639/10000000000) (66463639/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1998229697/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1965384869/10000000000) := imul_px (-1998229697/10000000000) (-1965384869/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-181620101/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-17258479/250000000) := imul_px (-181620101/2500000000) (-17258479/250000000) hp19 hs19 (by norm_num)
  have hS19 : (-1945614143/1000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-9418832909/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1828089493/625000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1868663913/625000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3456449/16777216) := rpow_mid 20 (by norm_num) rp265 rp266 h1 h2
  have hx20 : (3710605/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3725683/1048576) := imul_nn (3710605/1048576) (3725683/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3631/1024) (7539/1048576) (by norm_num) hx20
  have hc20 : (-1844408037/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9165236387/10000000000) := cos_encl2 _ (3631/1024) (isub (-1844408037/2000000000) (-9165236387/10000000000) (imul_py (-9193757099/10000000000) (-9193519473/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-14141543/5000000000) (14141543/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3999906921/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3867603601/10000000000) := sin_encl2 _ (3631/1024) (iadd (-3999906921/10000000000) (-3867603601/10000000000) (imul_py (-3933806099/10000000000) (-3933704423/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-33050411/5000000000) (33050411/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-379985709/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1866255631/10000000000) := imul_px (-379985709/2000000000) (-1866255631/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-206015621/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-196883547/2500000000) := imul_px (-206015621/2500000000) (-196883547/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-854242799/400000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20703921449/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (7106342351/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1455554421/500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (842163/4194304) := rpow_mid 21 (by norm_num) rp267 rp268 h1 h2
  have hx21 : (1885519/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1893041/524288) := imul_nn (1885519/524288) (1893041/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1845/512) (3761/524288) (by norm_num) hx21
  have hc21 : (-4491970877/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-35679083/40000000) := cos_encl2 _ (1845/512) (isub (-4491970877/5000000000) (-35679083/40000000) (imul_py (-8951971419/10000000000) (-1790348217/2000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-6394067/2000000000) (6394067/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-904184199/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4392371703/10000000000) := sin_encl2 _ (1845/512) (iadd (-904184199/2000000000) (-4392371703/10000000000) (imul_py (-891340737/2000000000) (-4456589013/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-6421731/1000000000) (6421731/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1803861461/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1769800729/10000000000) := imul_px (-1803861461/10000000000) (-1769800729/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-907743547/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-871504757/10000000000) := imul_px (-907743547/10000000000) (-871504757/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-5789982859/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-11236861089/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (27517625857/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (28239583663/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (1053455727/1000000000) (10946686343/10000000000) hM hS21 (by norm_num)
  have e2 := imul_nn (32505195543/10000000000) (33490381251/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (-37881090681/10000000000) (-37165815309/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (1289665533/2500000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (1454250457/2000000000) := iadd (1289665533/2500000000) (1454250457/2000000000) (iadd (43039752813/10000000000) (22218533797/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6866557797/2500000000) (-13273542161/5000000000) hT hS21 (by norm_num)
  have f2 := imul_py (-3336903929/2500000000) (-161236089/125000000) hM hI21 (by norm_num)
  have f3 := icmul (-19062614487/10000000000) (-18301599897/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (3734255829/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (5863145881/10000000000) := isub (3734255829/10000000000) (5863145881/10000000000) (isub (-3641836017/2500000000) (-6599734303/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1289665533/2500000000)^2 ≤ PRe 21 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3734255829/10000000000)^2 ≤ PIm 21 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 21 σ t (135/256) (17/32) (759/640) (842163/4194304) (1289665533/2500000000) (3734255829/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (759/640) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  refine ⟨25, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (759/640) ≤ t ∧ t ≤ (381/320) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp183 rp184 h1 h2
  have hx2 : (107745/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (108191/131072) := imul_nn (107745/131072) (108191/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1687/2048) (223/131072) (by norm_num) hx2
  have hc2 : (1356479413/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6807372099/10000000000) := cos_encl2 _ (1687/2048) (isub (1356479413/2000000000) (6807372099/10000000000) (imul_nn (424679979/625000000) (13589779/20000000) pt147.1 hd2.1 (by norm_num)) (imul_px (-12482599/10000000000) (12482599/10000000000) pt147.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7325286273/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7348417933/10000000000) := sin_encl2 _ (1687/2048) (iadd (7325286273/10000000000) (7348417933/10000000000) (imul_nn (7336846793/10000000000) (7336857413/10000000000) pt147.2 hd2.1 (by norm_num)) (imul_px (-289013/250000000) (289013/250000000) pt147.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (941167261/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4735972691/10000000000) := imul_nn (941167261/2000000000) (4735972691/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (317656849/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5112384947/10000000000) := imul_nn (317656849/625000000) (5112384947/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2941167261/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14735972691/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (317656849/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5112384947/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp185 rp186 h1 h2
  have hx3 : (683087/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (686001/524288) := imul_nn (683087/524288) (686001/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1337/1024) (1457/524288) (by norm_num) hx3
  have hc3 : (2593539987/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2647188157/10000000000) := cos_encl2 _ (1337/1024) (isub (2593539987/10000000000) (2647188157/10000000000) (imul_nn (655089753/2500000000) (655092283/2500000000) pt148.1 hd3.1 (by norm_num)) (imul_px (-1072761/400000000) (1072761/400000000) pt148.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (482162961/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9657860537/10000000000) := sin_encl2 _ (1337/1024) (iadd (482162961/500000000) (9657860537/10000000000) (imul_nn (1930108249/2000000000) (603161157/625000000) pt148.2 hd3.1 (by norm_num)) (imul_px (-291281/400000000) (291281/400000000) pt148.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (181633499/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (744752193/5000000000) := imul_nn (181633499/1250000000) (744752193/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1350693587/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1358557153/2500000000) := imul_nn (1350693587/2500000000) (1358557153/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (16158904297/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16225477077/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2621320983/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10546613559/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp187 rp188 h1 h2
  have hx4 : (107745/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (108191/65536) := imul_nn (107745/65536) (108191/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1687/1024) (223/65536) (by norm_num) hx4
  have hc4 : (-199955623/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-731963751/10000000000) := cos_encl2 _ (1687/1024) (isub (-199955623/2500000000) (-731963751/10000000000) (imul_py (-765895339/10000000000) (-95736363/1250000000) pt149.1 hd4.1 (by norm_num)) (imul_px (-33927153/10000000000) (33927153/10000000000) pt149.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1993592647/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9973233199/10000000000) := sin_encl2 _ (1687/1024) (iadd (1993592647/2000000000) (9973233199/10000000000) (imul_nn (1994113871/2000000000) (9970627079/10000000000) pt149.2 hd4.1 (by norm_num)) (imul_nx (-65153/250000000) (65153/250000000) pt149.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-387126551/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-352368319/10000000000) := imul_px (-387126551/10000000000) (-352368319/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4798590701/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1206800073/2500000000) := imul_nn (4798590701/10000000000) (1206800073/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (7885888873/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7936554379/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15283874633/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15373813851/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp189 rp190 h1 h2
  have hx5 : (2001409/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2009599/1048576) := imul_nn (2001409/1048576) (2009599/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3917/2048) (4095/1048576) (by norm_num) hx5
  have hc5 : (-423580183/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1657514107/5000000000) := cos_encl2 _ (3917/2048) (isub (-423580183/1250000000) (-1657514107/5000000000) (imul_py (-167592381/500000000) (-1675911029/5000000000) pt150.1 hd5.1 (by norm_num)) (imul_px (-9198461/2500000000) (9198461/2500000000) pt150.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9408362357/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4717307061/5000000000) := sin_encl2 _ (3917/2048) (iadd (9408362357/10000000000) (4717307061/5000000000) (imul_nn (2355363079/2500000000) (9421524163/10000000000) pt150.2 hd5.1 (by norm_num)) (imul_nx (-13089959/10000000000) (13089959/10000000000) pt150.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-364836829/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-709348417/5000000000) := imul_px (-364836829/2500000000) (-709348417/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2013197631/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1015774237/2500000000) := imul_nn (2013197631/5000000000) (1015774237/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (1431243043/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3613602981/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3862053979/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19436910799/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp191 rp192 h1 h2
  have hx6 : (1113849/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1118471/524288) := imul_nn (1113849/524288) (1118471/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (545/256) (2311/524288) (by norm_num) hx6
  have hc6 : (-5333228929/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-131459927/250000000) := cos_encl2 _ (545/256) (isub (-5333228929/10000000000) (-131459927/250000000) (imul_py (-5295838729/10000000000) (-66197341/125000000) pt151.1 hd6.1 (by norm_num)) (imul_px (-186951/50000000) (186951/50000000) pt151.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1691829991/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4252959617/5000000000) := sin_encl2 _ (545/256) (iadd (1691829991/2000000000) (4252959617/5000000000) (imul_nn (8482493391/10000000000) (4241287899/5000000000) pt151.2 hd6.1 (by norm_num)) (imul_nx (-5835859/2500000000) (5835859/2500000000) pt151.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-208774199/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2044090059/10000000000) := imul_px (-208774199/1000000000) (-2044090059/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (657662937/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (208107567/625000000) := imul_nn (657662937/2000000000) (208107567/625000000) hp6 hs6 (by norm_num)
  have hS6 : (305617211/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2482064373/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1129929229/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22766631871/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp193 rp194 h1 h2
  have hx7 : (604957/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (607459/262144) := imul_nn (604957/262144) (607459/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (37/16) (1251/262144) (by norm_num) hx7
  have hc7 : (-6790636639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1680046817/2500000000) := cos_encl2 _ (37/16) (isub (-6790636639/10000000000) (-1680046817/2500000000) (imul_py (-422215651/625000000) (-6755373491/10000000000) pt152.1 hd7.1 (by norm_num)) (imul_px (-35186223/10000000000) (35186223/10000000000) pt152.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7340864987/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3702712741/5000000000) := sin_encl2 _ (37/16) (iadd (7340864987/10000000000) (3702712741/5000000000) (imul_nn (1474620651/2000000000) (3686593607/5000000000) pt152.2 hd7.1 (by norm_num)) (imul_nx (-8059567/2500000000) (8059567/2500000000) pt152.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-613048229/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-602093609/2500000000) := imul_px (-613048229/2500000000) (-602093609/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2630812337/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (33427521/125000000) := imul_nn (2630812337/10000000000) (33427521/125000000) hp7 hs7 (by norm_num)
  have hS7 : (2443123881/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10001947429/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25229396917/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25440833551/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp195 rp196 h1 h2
  have hx8 : (323235/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (324573/131072) := imul_nn (323235/131072) (324573/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5061/2048) (669/131072) (by norm_num) hx8
  have hc8 : (-3933717959/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1950977673/2500000000) := cos_encl2 _ (5061/2048) (isub (-3933717959/5000000000) (-1950977673/2500000000) (imul_py (-7835724339/10000000000) (-7835622271/10000000000) pt153.1 hd8.1 (by norm_num)) (imul_px (-31711579/10000000000) (31711579/10000000000) pt153.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3086464729/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (78162481/125000000) := sin_encl2 _ (5061/2048) (iadd (3086464729/5000000000) (78162481/125000000) (imul_nn (388307719/625000000) (3106502217/5000000000) pt153.2 hd8.1 (by norm_num)) (imul_nx (-19997023/5000000000) (19997023/5000000000) pt153.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-662311451/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2606593087/10000000000) := imul_px (-662311451/2500000000) (-2606593087/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2061827189/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1052803617/5000000000) := imul_nn (2061827189/10000000000) (1052803617/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (178081243/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3697677171/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13645612053/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5509288157/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp197 rp198 h1 h2
  have hx9 : (2732179/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2743149/1048576) := imul_nn (2732179/1048576) (2743149/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5347/2048) (5485/1048576) (by norm_num) hx9
  have hc9 : (-8650740487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8597666633/10000000000) := cos_encl2 _ (5347/2048) (isub (-8650740487/10000000000) (-8597666633/10000000000) (imul_py (-2156065639/2500000000) (-2156036141/2500000000) pt154.1 hd9.1 (by norm_num)) (imul_px (-26477931/10000000000) (26477931/10000000000) pt154.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (627080667/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5106939963/10000000000) := sin_encl2 _ (5347/2048) (iadd (627080667/1250000000) (5106939963/10000000000) (imul_nn (5061758023/10000000000) (1265456819/2500000000) pt154.2 hd9.1 (by norm_num)) (imul_nx (-45112687/10000000000) (45112687/10000000000) pt154.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-547768643/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2698774193/10000000000) := imul_px (-547768643/2000000000) (-2698774193/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (49209547/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1616868277/10000000000) := imul_nn (49209547/312500000) (1616868277/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (876881301/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4696580149/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2886592961/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14581654531/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp199 rp200 h1 h2
  have hx10 : (2863369/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2875127/1048576) := imul_nn (2863369/1048576) (2875127/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1401/512) (5879/1048576) (by norm_num) hx10
  have hc10 : (-9212086247/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4583866013/5000000000) := cos_encl2 _ (1401/512) (isub (-9212086247/10000000000) (-4583866013/5000000000) (imul_py (-4594990679/5000000000) (-1837967383/2000000000) pt155.1 hd10.1 (by norm_num)) (imul_px (-22104889/10000000000) (22104889/10000000000) pt155.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (778206353/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (124816993/312500000) := sin_encl2 _ (1401/512) (iadd (778206353/2000000000) (124816993/312500000) (imul_nn (1971278393/5000000000) (788523751/2000000000) pt155.2 hd10.1 (by norm_num)) (imul_nx (-51525021/10000000000) (51525021/10000000000) pt155.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1380036983/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-272218683/1000000000) := imul_px (-1380036983/5000000000) (-272218683/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1155369223/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1196703109/10000000000) := imul_nn (1155369223/10000000000) (1196703109/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1624332539/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1974393319/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30021298833/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30360012171/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp201 rp202 h1 h2
  have hx11 : (745473/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (748543/262144) := imul_nn (745473/262144) (748543/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1459/512) (1535/262144) (by norm_num) hx11
  have hc11 : (-9593604039/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4779864573/5000000000) := cos_encl2 _ (1459/512) (isub (-9593604039/10000000000) (-4779864573/5000000000) (imul_py (-2394187171/2500000000) (-9576584501/10000000000) pt156.1 hd11.1 (by norm_num)) (imul_px (-3371071/2000000000) (3371071/2000000000) pt156.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2822394681/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2934598491/10000000000) := sin_encl2 _ (1459/512) (iadd (2822394681/10000000000) (2934598491/10000000000) (imul_nn (2878471911/10000000000) (2878521261/10000000000) pt156.2 hd11.1 (by norm_num)) (imul_nx (-5607723/1000000000) (5607723/1000000000) pt156.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2734500483/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-674859641/2500000000) := imul_px (-2734500483/10000000000) (-674859641/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (99622083/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (33458379/400000000) := imul_nn (99622083/1250000000) (33458379/400000000) hp11 hs11 (by norm_num)
  have hS11 : (-138770993/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-145009049/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30818275497/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15598235823/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp203 rp204 h1 h2
  have hx12 : (3089819/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3102309/1048576) := imul_nn (3089819/1048576) (3102309/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6047/2048) (6245/1048576) (by norm_num) hx12
  have hc12 : (-9833195603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9810647819/10000000000) := cos_encl2 _ (6047/2048) (isub (-9833195603/10000000000) (-9810647819/10000000000) (imul_py (-9822008809/10000000000) (-9821834613/10000000000) pt157.1 hd12.1 (by norm_num)) (imul_px (-5593397/5000000000) (5593397/5000000000) pt157.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (363960989/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1936832059/10000000000) := sin_encl2 _ (6047/2048) (iadd (363960989/2000000000) (1936832059/10000000000) (imul_nn (375660369/2000000000) (1878335159/10000000000) pt157.2 hd12.1 (by norm_num)) (imul_nx (-584969/100000000) (584969/100000000) pt157.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2678002379/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2646049747/10000000000) := imul_px (-2678002379/10000000000) (-2646049747/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (490823287/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (52748273/1000000000) := imul_nn (490823287/10000000000) (52748273/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-3788170323/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-210693437/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (978409337/312500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3965494297/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp205 rp206 h1 h2
  have hx13 : (3189569/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3202239/1048576) := imul_nn (3189569/1048576) (3202239/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3121/1024) (6335/1048576) (by norm_num) hx13
  have hc13 : (-2490437577/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4975129201/5000000000) := cos_encl2 _ (3121/1024) (isub (-2490437577/2500000000) (-4975129201/5000000000) (imul_py (-1991219041/2000000000) (-1991182701/2000000000) pt158.1 hd13.1 (by norm_num)) (imul_px (-5655103/10000000000) (5655103/10000000000) pt158.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (175174303/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (996188631/10000000000) := sin_encl2 _ (3121/1024) (iadd (175174303/2000000000) (996188631/10000000000) (imul_nn (936021531/10000000000) (187207723/2000000000) pt158.2 hd13.1 (by norm_num)) (imul_nx (-234961/39062500) (234961/39062500) pt158.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1300846999/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-20582257/80000000) := imul_px (-1300846999/5000000000) (-20582257/80000000) hp13 hc13 (by norm_num)
  have hi13 : (226469151/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (32521619/1250000000) := imul_nn (226469151/10000000000) (32521619/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-6389864321/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5943877117/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6307113587/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (999503979/312500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp207 rp208 h1 h2
  have hx14 : (410171/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (411845/131072) := imul_nn (410171/131072) (411845/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3211/1024) (837/131072) (by norm_num) hx14
  have hc14 : (-10000202459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9999251373/10000000000) := cos_encl2 _ (3211/1024) (isub (-10000202459/10000000000) (-9999251373/10000000000) (imul_py (-9999828861/10000000000) (-9999624971/10000000000) pt159.1 hd14.1 (by norm_num)) (imul_px (-186799/5000000000) (186799/5000000000) pt159.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-2676903/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (30590317/2500000000) := sin_encl2 _ (3211/1024) (iadd (-2676903/5000000000) (30590317/2500000000) (imul_nn (29251567/5000000000) (7313041/1250000000) pt159.2 hd14.1 (by norm_num)) (imul_nx (-3192847/500000000) (3192847/500000000) pt159.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-628091147/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1243179349/5000000000) := imul_px (-628091147/2500000000) (-1243179349/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-269009/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (3074099/1000000000) := imul_px (-269009/2000000000) (3074099/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-8902228909/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1686047163/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (3153422289/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (16007434159/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp209 rp210 h1 h2
  have hx15 : (3367265/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3380895/1048576) := imul_nn (3367265/1048576) (3380895/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3295/1024) (6815/1048576) (by norm_num) hx15
  have hc15 : (-1995188579/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-311432483/312500000) := cos_encl2 _ (3295/1024) (isub (-1995188579/2000000000) (-311432483/312500000) (imul_py (-1246374559/1250000000) (-9970785879/10000000000) pt160.1 hd15.1 (by norm_num)) (imul_nx (-4946423/10000000000) (4946423/10000000000) pt160.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-206468899/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-348125357/5000000000) := sin_encl2 _ (3295/1024) (iadd (-206468899/2500000000) (-348125357/5000000000) (imul_py (-761071193/10000000000) (-761055117/10000000000) pt160.2 hd15.1 (by norm_num)) (imul_nx (-64804403/10000000000) (64804403/10000000000) pt160.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-37771479/156250000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-298689031/1250000000) := imul_px (-37771479/156250000) (-298689031/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-5003163/250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-166940237/10000000000) := imul_px (-5003163/250000000) (-166940237/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2263920713/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10819748063/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (3133409637/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (31847928081/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp211 rp212 h1 h2
  have hx16 : (3447459/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3461469/1048576) := imul_nn (3447459/1048576) (3461469/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6747/2048) (7005/1048576) (by norm_num) hx16
  have hc16 : (-9893596251/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2468258519/2500000000) := cos_encl2 _ (6747/2048) (isub (-9893596251/10000000000) (-2468258519/2500000000) (imul_py (-2470856359/2500000000) (-9883204891/10000000000) pt161.1 hd16.1 (by norm_num)) (imul_nx (-2034163/2000000000) (2034163/2000000000) pt161.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1588491763/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-728202783/5000000000) := sin_encl2 _ (6747/2048) (iadd (-1588491763/10000000000) (-728202783/5000000000) (imul_py (-380616413/2500000000) (-1522431677/10000000000) pt161.2 hd16.1 (by norm_num)) (imul_nx (-66026111/10000000000) (66026111/10000000000) pt161.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2317783767/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-228804869/1000000000) := imul_px (-2317783767/10000000000) (-228804869/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (-1453663/39062500) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-337518013/10000000000) := imul_px (-1453663/39062500) (-337518013/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-3409346833/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-13107796753/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15480979321/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (7877602517/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp213 rp214 h1 h2
  have hx17 : (3523229/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3537251/1048576) := imul_nn (3523229/1048576) (3537251/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6895/2048) (7011/1048576) (by norm_num) hx17
  have hc17 : (-9762627569/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4866280533/5000000000) := cos_encl2 _ (6895/2048) (isub (-9762627569/10000000000) (-4866280533/5000000000) (imul_py (-4873851631/5000000000) (-9747485373/10000000000) pt162.1 hd17.1 (by norm_num)) (imul_nx (-14924307/10000000000) (14924307/10000000000) pt162.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1148638799/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2166877307/10000000000) := sin_encl2 _ (6895/2048) (iadd (-1148638799/5000000000) (-2166877307/10000000000) (imul_py (-174383/781250) (-446410501/2000000000) pt162.2 hd17.1 (by norm_num)) (imul_nx (-32587599/5000000000) (32587599/5000000000) pt162.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2215663723/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-68266457/312500000) := imul_px (-2215663723/10000000000) (-68266457/312500000) hp17 hc17 (by norm_num)
  have hi17 : (-521375481/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-121591869/2500000000) := imul_px (-521375481/10000000000) (-121591869/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-3170610211/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-15292323377/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (30440583161/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (969501331/312500000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp215 rp216 h1 h2
  have hx18 : (898575/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (902129/262144) := imul_nn (898575/262144) (902129/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3517/1024) (1777/262144) (by norm_num) hx18
  have hc18 : (-959345883/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4777042207/5000000000) := cos_encl2 _ (3517/1024) (isub (-959345883/1000000000) (-4777042207/5000000000) (imul_py (-1914776321/2000000000) (-9573661639/10000000000) pt163.1 hd18.1 (by norm_num)) (imul_nx (-783089/400000000) (783089/400000000) pt163.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1476470701/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-176442361/625000000) := sin_encl2 _ (3517/1024) (iadd (-1476470701/5000000000) (-176442361/625000000) (imul_py (-2888042767/10000000000) (-2887976411/10000000000) pt163.2 hd18.1 (by norm_num)) (imul_nx (-12979727/2000000000) (12979727/2000000000) pt163.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-422618757/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2080792089/10000000000) := imul_px (-422618757/2000000000) (-2080792089/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-650426737/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-307420243/5000000000) := imul_px (-650426737/10000000000) (-307420243/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-449153621/250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-8686557733/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3723769553/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (15204601053/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp217 rp218 h1 h2
  have hx19 : (457693/131072) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (459555/131072) := imul_nn (457693/131072) (459555/131072) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3583/1024) (931/131072) (by norm_num) hx19
  have hc19 : (-9392839071/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-467145033/500000000) := cos_encl2 _ (3583/1024) (isub (-9392839071/10000000000) (-467145033/500000000) (imul_py (-374719521/400000000) (-4683875853/5000000000) pt164.1 hd19.1 (by norm_num)) (imul_nx (-12425523/5000000000) (12425523/5000000000) pt164.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-142609041/400000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3432056757/10000000000) := sin_encl2 _ (3583/1024) (iadd (-142609041/400000000) (-3432056757/10000000000) (imul_py (-3498685521/10000000000) (-3498597261/10000000000) pt164.2 hd19.1 (by norm_num)) (imul_nx (-8317563/1250000000) (8317563/1250000000) pt164.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2011173713/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-494400257/2500000000) := imul_px (-2011173713/10000000000) (-494400257/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-76337823/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-726459503/10000000000) := imul_px (-76337823/1000000000) (-726459503/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-19977318553/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-9675358247/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (14513389097/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (29682742603/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp219 rp220 h1 h2
  have hx20 : (3724905/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3740055/1048576) := imul_nn (3724905/1048576) (3740055/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3645/1024) (7575/1048576) (by norm_num) hx20
  have hc20 : (-573027533/625000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9109555063/10000000000) := cos_encl2 _ (3645/1024) (isub (-573027533/625000000) (-9109555063/10000000000) (imul_py (-9139117033/10000000000) (-4569439279/5000000000) pt165.1 hd20.1 (by norm_num)) (imul_nx (-5864699/2000000000) (5864699/2000000000) pt165.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1031288043/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3993002773/10000000000) := sin_encl2 _ (3645/1024) (iadd (-1031288043/2500000000) (-3993002773/10000000000) (imul_py (-63423913/156250000) (-4059024513/10000000000) pt165.2 hd20.1 (by norm_num)) (imul_nx (-3301087/500000000) (3301087/500000000) pt165.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1911119527/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-938375799/5000000000) := imul_px (-1911119527/10000000000) (-938375799/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-429934559/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-822638897/10000000000) := imul_px (-429934559/5000000000) (-822638897/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-68401369/31250000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-5306867023/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (7041727269/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (14430051853/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp221 rp222 h1 h2
  have hx21 : (3785849/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3800967/1048576) := imul_nn (3785849/1048576) (3800967/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7409/2048) (7559/1048576) (by norm_num) hx21
  have hc21 : (-1115125823/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8854699357/10000000000) := cos_encl2 _ (7409/2048) (isub (-1115125823/1250000000) (-8854699357/10000000000) (imul_py (-4443984221/5000000000) (-8887737499/10000000000) pt166.1 hd21.1 (by norm_num)) (imul_nx (-16519071/5000000000) (16519071/5000000000) pt166.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-929417153/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1129705769/2500000000) := sin_encl2 _ (7409/2048) (iadd (-929417153/2000000000) (-1129705769/2500000000) (imul_py (-4583013963/10000000000) (-2291447439/5000000000) pt166.2 hd21.1 (by norm_num)) (imul_nx (-32035901/5000000000) (32035901/5000000000) pt166.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1812654267/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-444477147/2500000000) := imul_px (-1812654267/10000000000) (-444477147/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-1475373/15625000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-226830241/2500000000) := imul_px (-1475373/15625000) (-226830241/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-23701092347/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-575134417/250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (6805667589/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (13976391371/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp223 rp224 h1 h2
  have hx22 : (1921741/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1929523/524288) := imul_nn (1921741/524288) (1929523/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3761/1024) (3891/524288) (by norm_num) hx22
  have hc22 : (-8659298373/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4291931761/5000000000) := cos_encl2 _ (3761/1024) (isub (-8659298373/10000000000) (-4291931761/5000000000) (imul_py (-4310849833/5000000000) (-8621462229/10000000000) pt167.1 hd22.1 (by norm_num)) (imul_nx (-37598707/10000000000) (37598707/10000000000) pt167.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-160318039/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5002065949/10000000000) := sin_encl2 _ (3761/1024) (iadd (-160318039/312500000) (-5002065949/10000000000) (imul_py (-5066191359/10000000000) (-2533025919/5000000000) pt167.2 hd22.1 (by norm_num)) (imul_nx (-63985889/10000000000) (63985889/10000000000) pt167.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-858575903/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-420440173/2500000000) := imul_px (-858575903/5000000000) (-420440173/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-508660907/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-245002669/2500000000) := imul_px (-508660907/5000000000) (-245002669/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-25418244153/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-6171784343/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (13102674271/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (13486386033/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (401357/2097152) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1625215/8388608) := rpow_mid 23 (by norm_num) rp225 rp226 h1 h2
  have hx23 : (1949565/524288) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (1957507/524288) := imul_nn (1949565/524288) (1957507/524288) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7631/2048) (3971/524288) (by norm_num) hx23
  have hc23 : (-4190886911/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1037244003/1250000000) := cos_encl2 _ (7631/2048) (isub (-4190886911/5000000000) (-1037244003/1250000000) (imul_py (-8339982533/10000000000) (-8339743313/10000000000) pt168.1 hd23.1 (by norm_num)) (imul_nx (-41791289/10000000000) (41791289/10000000000) pt168.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1116167707/2000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2727172427/5000000000) := sin_encl2 _ (7631/2048) (iadd (-1116167707/2000000000) (-2727172427/5000000000) (imul_py (-1379417707/2500000000) (-5517512561/10000000000) pt168.2 hd23.1 (by norm_num)) (imul_nx (-63167707/10000000000) (63167707/10000000000) pt168.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-811945471/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-397019521/2500000000) := imul_px (-811945471/5000000000) (-397019521/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-1081235707/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-260965763/2500000000) := imul_px (-1081235707/10000000000) (-260965763/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (-5408427019/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-821100483/312500000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (5024822567/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (12964454507/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (784899/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (794705/4194304) := rpow_mid 24 (by norm_num) rp227 rp228 h1 h2
  have hx24 : (987985/262144) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (991919/262144) := imul_nn (987985/262144) (991919/262144) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3867/1024) (1967/262144) (by norm_num) hx24
  have hc24 : (-4048274843/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4003665993/5000000000) := cos_encl2 _ (3867/1024) (isub (-4048274843/5000000000) (-4003665993/5000000000) (imul_py (-322082167/400000000) (-8051827497/10000000000) pt169.1 hd24.1 (by norm_num)) (imul_nx (-44495511/10000000000) (44495511/10000000000) pt169.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-5849979/9765625) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2934687113/5000000000) := sin_encl2 _ (3867/1024) (iadd (-5849979/9765625) (-2934687113/5000000000) (imul_py (-592995983/1000000000) (-1482448223/2500000000) pt169.2 hd24.1 (by norm_num)) (imul_nx (-30209333/5000000000) (30209333/5000000000) pt169.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1534073/10000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-749224051/5000000000) := imul_px (-1534073/10000000) (-749224051/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-283752903/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-274590609/2500000000) := imul_px (-283752903/2500000000) (-274590609/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (-5715241619/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-13886831779/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (23989101223/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (12415273289/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (768183/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (48619/262144) := rpow_mid 25 (by norm_num) rp269 rp270 h1 h2
  have hx25 : (4002351/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4018641/1048576) := imul_nn (4002351/1048576) (4018641/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7833/2048) (8145/1048576) (by norm_num) hx25
  have hc25 : (-7805137003/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3853421023/5000000000) := cos_encl2 _ (7833/2048) (isub (-7805137003/10000000000) (-3853421023/5000000000) (imul_py (-193902663/250000000) (-7755872529/10000000000) pt170.1 hd25.1 (by norm_num)) (imul_nx (-49030483/10000000000) (49030483/10000000000) pt170.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6372363191/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6251678897/10000000000) := sin_encl2 _ (7833/2048) (iadd (-6372363191/10000000000) (-6251678897/10000000000) (imul_py (-3156058129/5000000000) (-631192583/1000000000) pt170.2 hd25.1 (by norm_num)) (imul_nx (-60246933/10000000000) (60246933/10000000000) pt170.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1447593521/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1411501179/10000000000) := imul_px (-1447593521/10000000000) (-1411501179/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-295465399/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1144989359/10000000000) := imul_px (-295465399/2500000000) (-1144989359/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-1876487601/625000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-29185164737/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (22807239627/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (23685557219/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_nx (344863763/250000000) (7154108979/5000000000) hM hS25 (by norm_num)
  have e2 := imul_nn (5409592149/2000000000) (7050154141/2500000000) hT hI25 (by norm_num)
  have e3 := icmul (-1447593521/400000000) (-1411501179/400000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (116316831/250000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (7221305047/10000000000) := iadd (116316831/250000000) (7221305047/10000000000) (iadd (8168502253/2000000000) (21254417261/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-44683861/12500000) (-6922356261/2000000000) hT hS25 (by norm_num)
  have f2 := imul_py (-11287648363/10000000000) (-5389992177/5000000000) hM hI25 (by norm_num)
  have f3 := icmul (-295465399/100000000) (-1144989359/400000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (3657629529/10000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (3111203479/5000000000) := isub (3657629529/10000000000) (3111203479/5000000000) (isub (-12483552223/5000000000) (-11662066471/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (116316831/250000000)^2 ≤ PRe 25 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3657629529/10000000000)^2 ≤ PIm 25 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 25 σ t (67/128) (135/256) (381/320) (48619/262144) (116316831/250000000) (3657629529/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (759/640) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  refine ⟨22, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (759/640) ≤ t ∧ t ≤ (381/320) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp229 rp230 h1 h2
  have hx2 : (107745/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (108191/131072) := imul_nn (107745/131072) (108191/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1687/2048) (223/131072) (by norm_num) hx2
  have hc2 : (1356479413/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6807372099/10000000000) := cos_encl2 _ (1687/2048) (isub (1356479413/2000000000) (6807372099/10000000000) (imul_nn (424679979/625000000) (13589779/20000000) pt147.1 hd2.1 (by norm_num)) (imul_px (-12482599/10000000000) (12482599/10000000000) pt147.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7325286273/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7348417933/10000000000) := sin_encl2 _ (1687/2048) (iadd (7325286273/10000000000) (7348417933/10000000000) (imul_nn (7336846793/10000000000) (7336857413/10000000000) pt147.2 hd2.1 (by norm_num)) (imul_px (-289013/250000000) (289013/250000000) pt147.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4693112147/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (73799481/156250000) := imul_nn (4693112147/10000000000) (73799481/156250000) hp2 hc2 (by norm_num)
  have hi2 : (633595867/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1019712247/2000000000) := imul_nn (633595867/1250000000) (1019712247/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (14693112147/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (230049481/156250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (633595867/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1019712247/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp231 rp232 h1 h2
  have hx3 : (683087/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (686001/524288) := imul_nn (683087/524288) (686001/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1337/1024) (1457/524288) (by norm_num) hx3
  have hc3 : (2593539987/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2647188157/10000000000) := cos_encl2 _ (1337/1024) (isub (2593539987/10000000000) (2647188157/10000000000) (imul_nn (655089753/2500000000) (655092283/2500000000) pt148.1 hd3.1 (by norm_num)) (imul_px (-1072761/400000000) (1072761/400000000) pt148.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (482162961/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9657860537/10000000000) := sin_encl2 _ (1337/1024) (iadd (482162961/500000000) (9657860537/10000000000) (imul_nn (1930108249/2000000000) (603161157/625000000) pt148.2 hd3.1 (by norm_num)) (imul_px (-291281/400000000) (291281/400000000) pt148.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (289369111/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1483125939/10000000000) := imul_nn (289369111/2000000000) (1483125939/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2689819091/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (216438313/400000000) := imul_nn (2689819091/5000000000) (216438313/400000000) hp3 hs3 (by norm_num)
  have hS3 : (8069978851/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16206292723/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5224202559/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (525475953/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp233 rp234 h1 h2
  have hx4 : (107745/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (108191/65536) := imul_nn (107745/65536) (108191/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1687/1024) (223/65536) (by norm_num) hx4
  have hc4 : (-199955623/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-731963751/10000000000) := cos_encl2 _ (1687/1024) (isub (-199955623/2500000000) (-731963751/10000000000) (imul_py (-765895339/10000000000) (-95736363/1250000000) pt149.1 hd4.1 (by norm_num)) (imul_px (-33927153/10000000000) (33927153/10000000000) pt149.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1993592647/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9973233199/10000000000) := sin_encl2 _ (1687/1024) (iadd (1993592647/2000000000) (9973233199/10000000000) (imul_nn (1994113871/2000000000) (9970627079/10000000000) pt149.2 hd4.1 (by norm_num)) (imul_nx (-65153/250000000) (65153/250000000) pt149.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-192517923/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-350465333/10000000000) := imul_px (-192517923/5000000000) (-350465333/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4772675637/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2400565321/5000000000) := imul_nn (4772675637/10000000000) (2400565321/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (123085327/78125000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1585582739/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3044216151/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7655324851/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp235 rp236 h1 h2
  have hx5 : (2001409/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2009599/1048576) := imul_nn (2001409/1048576) (2009599/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3917/2048) (4095/1048576) (by norm_num) hx5
  have hc5 : (-423580183/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1657514107/5000000000) := cos_encl2 _ (3917/2048) (isub (-423580183/1250000000) (-1657514107/5000000000) (imul_py (-167592381/500000000) (-1675911029/5000000000) pt150.1 hd5.1 (by norm_num)) (imul_px (-9198461/2500000000) (9198461/2500000000) pt150.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9408362357/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4717307061/5000000000) := sin_encl2 _ (3917/2048) (iadd (9408362357/10000000000) (4717307061/5000000000) (imul_nn (2355363079/2500000000) (9421524163/10000000000) pt150.2 hd5.1 (by norm_num)) (imul_nx (-13089959/10000000000) (13089959/10000000000) pt150.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1450201313/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1409805631/10000000000) := imul_px (-1450201313/10000000000) (-1409805631/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4001161189/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4037632759/10000000000) := imul_nn (4001161189/10000000000) (4037632759/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14304720543/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14446021759/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2402780243/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19348282461/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp237 rp238 h1 h2
  have hx6 : (1113849/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1118471/524288) := imul_nn (1113849/524288) (1118471/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (545/256) (2311/524288) (by norm_num) hx6
  have hc6 : (-5333228929/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-131459927/250000000) := cos_encl2 _ (545/256) (isub (-5333228929/10000000000) (-131459927/250000000) (imul_py (-5295838729/10000000000) (-66197341/125000000) pt151.1 hd6.1 (by norm_num)) (imul_px (-186951/50000000) (186951/50000000) pt151.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1691829991/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4252959617/5000000000) := sin_encl2 _ (545/256) (iadd (1691829991/2000000000) (4252959617/5000000000) (imul_nn (8482493391/10000000000) (4241287899/5000000000) pt151.2 hd6.1 (by norm_num)) (imul_nx (-5835859/2500000000) (5835859/2500000000) pt151.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-103659047/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2029833301/10000000000) := imul_px (-103659047/500000000) (-2029833301/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3265379929/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3306497783/10000000000) := imul_nn (3265379929/10000000000) (3306497783/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12231539603/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6208094229/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22487621873/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5663695061/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp239 rp240 h1 h2
  have hx7 : (604957/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (607459/262144) := imul_nn (604957/262144) (607459/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (37/16) (1251/262144) (by norm_num) hx7
  have hc7 : (-6790636639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1680046817/2500000000) := cos_encl2 _ (37/16) (isub (-6790636639/10000000000) (-1680046817/2500000000) (imul_py (-422215651/625000000) (-6755373491/10000000000) pt152.1 hd7.1 (by norm_num)) (imul_px (-35186223/10000000000) (35186223/10000000000) pt152.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7340864987/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3702712741/5000000000) := sin_encl2 _ (37/16) (iadd (7340864987/10000000000) (3702712741/5000000000) (imul_nn (1474620651/2000000000) (3686593607/5000000000) pt152.2 hd7.1 (by norm_num)) (imul_nx (-8059567/2500000000) (8059567/2500000000) pt152.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-60840601/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-478027439/2000000000) := imul_px (-60840601/250000000) (-478027439/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1305445351/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (106158067/400000000) := imul_nn (1305445351/5000000000) (106158067/400000000) hp7 hs7 (by norm_num)
  have hS7 : (9797915563/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10026051263/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1003940503/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25308731919/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp241 rp242 h1 h2
  have hx8 : (323235/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (324573/131072) := imul_nn (323235/131072) (324573/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5061/2048) (669/131072) (by norm_num) hx8
  have hc8 : (-3933717959/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1950977673/2500000000) := cos_encl2 _ (5061/2048) (isub (-3933717959/5000000000) (-1950977673/2500000000) (imul_py (-7835724339/10000000000) (-7835622271/10000000000) pt153.1 hd8.1 (by norm_num)) (imul_px (-31711579/10000000000) (31711579/10000000000) pt153.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3086464729/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (78162481/125000000) := sin_encl2 _ (5061/2048) (iadd (3086464729/5000000000) (78162481/125000000) (imul_nn (388307719/625000000) (3106502217/5000000000) pt153.2 hd8.1 (by norm_num)) (imul_nx (-19997023/5000000000) (19997023/5000000000) pt153.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-525562713/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2585506007/10000000000) := imul_px (-525562713/2000000000) (-2585506007/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (511286803/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2088572999/10000000000) := imul_nn (511286803/2500000000) (2088572999/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3585050999/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (930068157/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27143659787/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13698652459/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp243 rp244 h1 h2
  have hx9 : (2732179/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2743149/1048576) := imul_nn (2732179/1048576) (2743149/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5347/2048) (5485/1048576) (by norm_num) hx9
  have hc9 : (-8650740487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8597666633/10000000000) := cos_encl2 _ (5347/2048) (isub (-8650740487/10000000000) (-8597666633/10000000000) (imul_py (-2156065639/2500000000) (-2156036141/2500000000) pt154.1 hd9.1 (by norm_num)) (imul_px (-26477931/10000000000) (26477931/10000000000) pt154.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (627080667/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5106939963/10000000000) := sin_encl2 _ (5347/2048) (iadd (627080667/1250000000) (5106939963/10000000000) (imul_nn (5061758023/10000000000) (1265456819/2500000000) pt154.2 hd9.1 (by norm_num)) (imul_nx (-45112687/10000000000) (45112687/10000000000) pt154.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2715436449/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2675709867/10000000000) := imul_px (-2715436449/10000000000) (-2675709867/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1561247719/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (20038127/125000000) := imul_nn (1561247719/10000000000) (20038127/125000000) hp9 hs9 (by norm_num)
  have hS9 : (4454665549/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4764835389/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14352453753/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14500177539/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp245 rp246 h1 h2
  have hx10 : (2863369/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2875127/1048576) := imul_nn (2863369/1048576) (2875127/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1401/512) (5879/1048576) (by norm_num) hx10
  have hc10 : (-9212086247/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4583866013/5000000000) := cos_encl2 _ (1401/512) (isub (-9212086247/10000000000) (-4583866013/5000000000) (imul_py (-4594990679/5000000000) (-1837967383/2000000000) pt155.1 hd10.1 (by norm_num)) (imul_px (-22104889/10000000000) (22104889/10000000000) pt155.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (778206353/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (124816993/312500000) := sin_encl2 _ (1401/512) (iadd (778206353/2000000000) (124816993/312500000) (imul_nn (1971278393/5000000000) (788523751/2000000000) pt155.2 hd10.1 (by norm_num)) (imul_nx (-51525021/10000000000) (51525021/10000000000) pt155.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1367679867/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2697811807/10000000000) := imul_px (-1367679867/5000000000) (-2697811807/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (17890997/156250000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2964969/25000000) := imul_nn (17890997/156250000) (2964969/25000000) hp10 hs10 (by norm_num)
  have hS10 : (343861163/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1033511791/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14924965657/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15093171339/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp247 rp248 h1 h2
  have hx11 : (745473/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (748543/262144) := imul_nn (745473/262144) (748543/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1459/512) (1535/262144) (by norm_num) hx11
  have hc11 : (-9593604039/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4779864573/5000000000) := cos_encl2 _ (1459/512) (isub (-9593604039/10000000000) (-4779864573/5000000000) (imul_py (-2394187171/2500000000) (-9576584501/10000000000) pt156.1 hd11.1 (by norm_num)) (imul_px (-3371071/2000000000) (3371071/2000000000) pt156.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2822394681/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2934598491/10000000000) := sin_encl2 _ (1459/512) (iadd (2822394681/10000000000) (2934598491/10000000000) (imul_nn (2878471911/10000000000) (2878521261/10000000000) pt156.2 hd11.1 (by norm_num)) (imul_nx (-5607723/1000000000) (5607723/1000000000) pt156.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2709006883/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2674271449/10000000000) := imul_px (-2709006883/10000000000) (-2674271449/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (789546377/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (103582651/1250000000) := imul_nn (789546377/10000000000) (103582651/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (-247425267/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-607247867/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30639477691/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15507501943/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp249 rp250 h1 h2
  have hx12 : (3089819/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3102309/1048576) := imul_nn (3089819/1048576) (3102309/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6047/2048) (6245/1048576) (by norm_num) hx12
  have hc12 : (-9833195603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9810647819/10000000000) := cos_encl2 _ (6047/2048) (isub (-9833195603/10000000000) (-9810647819/10000000000) (imul_py (-9822008809/10000000000) (-9821834613/10000000000) pt157.1 hd12.1 (by norm_num)) (imul_px (-5593397/5000000000) (5593397/5000000000) pt157.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (363960989/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1936832059/10000000000) := sin_encl2 _ (6047/2048) (iadd (363960989/2000000000) (1936832059/10000000000) (imul_nn (375660369/2000000000) (1878335159/10000000000) pt157.2 hd12.1 (by norm_num)) (imul_nx (-584969/100000000) (584969/100000000) pt157.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2652134087/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-524097859/2000000000) := imul_px (-2652134087/10000000000) (-524097859/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (243041003/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (261193743/5000000000) := imul_nn (243041003/5000000000) (261193743/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-728367031/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1613868581/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31125559697/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7884347843/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp251 rp252 h1 h2
  have hx13 : (3189569/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3202239/1048576) := imul_nn (3189569/1048576) (3202239/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3121/1024) (6335/1048576) (by norm_num) hx13
  have hc13 : (-2490437577/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4975129201/5000000000) := cos_encl2 _ (3121/1024) (isub (-2490437577/2500000000) (-4975129201/5000000000) (imul_py (-1991219041/2000000000) (-1991182701/2000000000) pt158.1 hd13.1 (by norm_num)) (imul_px (-5655103/10000000000) (5655103/10000000000) pt158.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (175174303/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (996188631/10000000000) := sin_encl2 _ (3121/1024) (iadd (175174303/2000000000) (996188631/10000000000) (imul_nn (936021531/10000000000) (187207723/2000000000) pt158.2 hd13.1 (by norm_num)) (imul_nx (-234961/39062500) (234961/39062500) pt158.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-643939123/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1273566859/5000000000) := imul_px (-643939123/2500000000) (-1273566859/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (4484229/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (128789583/5000000000) := imul_nn (4484229/200000000) (128789583/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-6217591647/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-36092943/62500000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (31349771147/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (15897485269/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4171735/16777216) := rpow_mid 14 (by norm_num) rp253 rp254 h1 h2
  have hx14 : (410171/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (411845/131072) := imul_nn (410171/131072) (411845/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3211/1024) (837/131072) (by norm_num) hx14
  have hc14 : (-10000202459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9999251373/10000000000) := cos_encl2 _ (3211/1024) (isub (-10000202459/10000000000) (-9999251373/10000000000) (imul_py (-9999828861/10000000000) (-9999624971/10000000000) pt159.1 hd14.1 (by norm_num)) (imul_px (-186799/5000000000) (186799/5000000000) pt159.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-2676903/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (30590317/2500000000) := sin_encl2 _ (3211/1024) (iadd (-2676903/5000000000) (30590317/2500000000) (imul_nn (29251567/5000000000) (7313041/1250000000) pt159.2 hd14.1 (by norm_num)) (imul_nx (-3192847/500000000) (3192847/500000000) pt159.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2486598171/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2460858759/10000000000) := imul_px (-2486598171/10000000000) (-2460858759/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-213/1600000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (6085143/2000000000) := imul_px (-213/1600000) (6085143/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4352094909/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-8235729639/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (31348439897/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (31825396253/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4022683/16777216) := rpow_mid 15 (by norm_num) rp255 rp256 h1 h2
  have hx15 : (3367265/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3380895/1048576) := imul_nn (3367265/1048576) (3380895/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3295/1024) (6815/1048576) (by norm_num) hx15
  have hc15 : (-1995188579/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-311432483/312500000) := cos_encl2 _ (3295/1024) (isub (-1995188579/2000000000) (-311432483/312500000) (imul_py (-1246374559/1250000000) (-9970785879/10000000000) pt160.1 hd15.1 (by norm_num)) (imul_nx (-4946423/10000000000) (4946423/10000000000) pt160.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-206468899/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-348125357/5000000000) := sin_encl2 _ (3295/1024) (iadd (-206468899/2500000000) (-348125357/5000000000) (imul_py (-761071193/10000000000) (-761055117/10000000000) pt160.2 hd15.1 (by norm_num)) (imul_nx (-64804403/10000000000) (64804403/10000000000) pt160.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2391937727/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-472873677/2000000000) := imul_px (-2391937727/10000000000) (-472873677/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-4950517/250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-165183593/10000000000) := imul_px (-4950517/250000000) (-165183593/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2219225509/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1325012253/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (31150419217/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1583010633/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 16 (by norm_num) rp257 rp258 h1 h2
  have hx16 : (3447459/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3461469/1048576) := imul_nn (3447459/1048576) (3461469/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6747/2048) (7005/1048576) (by norm_num) hx16
  have hc16 : (-9893596251/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2468258519/2500000000) := cos_encl2 _ (6747/2048) (isub (-9893596251/10000000000) (-2468258519/2500000000) (imul_py (-2470856359/2500000000) (-9883204891/10000000000) pt161.1 hd16.1 (by norm_num)) (imul_nx (-2034163/2000000000) (2034163/2000000000) pt161.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1588491763/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-728202783/5000000000) := sin_encl2 _ (6747/2048) (iadd (-1588491763/10000000000) (-728202783/5000000000) (imul_py (-380616413/2500000000) (-1522431677/10000000000) pt161.2 hd16.1 (by norm_num)) (imul_nx (-66026111/10000000000) (66026111/10000000000) pt161.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2292816867/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2263401437/10000000000) := imul_px (-2292816867/10000000000) (-2263401437/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-368129103/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-333882211/10000000000) := imul_px (-368129103/10000000000) (-333882211/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-3347236103/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12863499461/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15391145057/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (31326330449/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3765743/16777216) := rpow_mid 17 (by norm_num) rp259 rp260 h1 h2
  have hx17 : (3523229/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3537251/1048576) := imul_nn (3523229/1048576) (3537251/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6895/2048) (7011/1048576) (by norm_num) hx17
  have hc17 : (-9762627569/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4866280533/5000000000) := cos_encl2 _ (6895/2048) (isub (-9762627569/10000000000) (-4866280533/5000000000) (imul_py (-4873851631/5000000000) (-9747485373/10000000000) pt162.1 hd17.1 (by norm_num)) (imul_nx (-14924307/10000000000) (14924307/10000000000) pt162.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1148638799/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2166877307/10000000000) := sin_encl2 _ (6895/2048) (iadd (-1148638799/5000000000) (-2166877307/10000000000) (imul_py (-174383/781250) (-446410501/2000000000) pt162.2 hd17.1 (by norm_num)) (imul_nx (-32587599/5000000000) (32587599/5000000000) pt162.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1095639063/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2160482977/10000000000) := imul_px (-1095639063/5000000000) (-2160482977/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-515637221/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-9620287/200000000) := imul_px (-515637221/10000000000) (-9620287/200000000) hp17 hs17 (by norm_num)
  have hS17 : (-7790111269/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-7511991219/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (30266652893/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (30845316099/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3653929/16777216) := rpow_mid 18 (by norm_num) rp261 rp262 h1 h2
  have hx18 : (898575/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (902129/262144) := imul_nn (898575/262144) (902129/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3517/1024) (1777/262144) (by norm_num) hx18
  have hc18 : (-959345883/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4777042207/5000000000) := cos_encl2 _ (3517/1024) (isub (-959345883/1000000000) (-4777042207/5000000000) (imul_py (-1914776321/2000000000) (-9573661639/10000000000) pt163.1 hd18.1 (by norm_num)) (imul_nx (-783089/400000000) (783089/400000000) pt163.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1476470701/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-176442361/625000000) := sin_encl2 _ (3517/1024) (iadd (-1476470701/5000000000) (-176442361/625000000) (imul_py (-2888042767/10000000000) (-2887976411/10000000000) pt163.2 hd18.1 (by norm_num)) (imul_nx (-12979727/2000000000) (12979727/2000000000) pt163.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-65292823/312500000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2057430811/10000000000) := imul_px (-65292823/312500000) (-2057430811/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-25724979/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-121587521/2000000000) := imul_px (-25724979/400000000) (-121587521/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (-8834796437/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-17081413249/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (14811764209/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (15118689247/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3551219/16777216) := rpow_mid 19 (by norm_num) rp263 rp264 h1 h2
  have hx19 : (457693/131072) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (459555/131072) := imul_nn (457693/131072) (459555/131072) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3583/1024) (931/131072) (by norm_num) hx19
  have hc19 : (-9392839071/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-467145033/500000000) := cos_encl2 _ (3583/1024) (isub (-9392839071/10000000000) (-467145033/500000000) (imul_py (-374719521/400000000) (-4683875853/5000000000) pt164.1 hd19.1 (by norm_num)) (imul_nx (-12425523/5000000000) (12425523/5000000000) pt164.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-142609041/400000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3432056757/10000000000) := sin_encl2 _ (3583/1024) (iadd (-142609041/400000000) (-3432056757/10000000000) (imul_py (-3498685521/10000000000) (-3498597261/10000000000) pt164.2 hd19.1 (by norm_num)) (imul_nx (-8317563/1250000000) (8317563/1250000000) pt164.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-397634847/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-488746391/2500000000) := imul_px (-397634847/2000000000) (-488746391/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-23582761/312500000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-179537963/2500000000) := imul_px (-23582761/312500000) (-179537963/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-19657767109/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19036398813/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (14434440033/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (14759613321/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3456449/16777216) := rpow_mid 20 (by norm_num) rp265 rp266 h1 h2
  have hx20 : (3724905/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3740055/1048576) := imul_nn (3724905/1048576) (3740055/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3645/1024) (7575/1048576) (by norm_num) hx20
  have hc20 : (-573027533/625000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9109555063/10000000000) := cos_encl2 _ (3645/1024) (isub (-573027533/625000000) (-9109555063/10000000000) (imul_py (-9139117033/10000000000) (-4569439279/5000000000) pt165.1 hd20.1 (by norm_num)) (imul_nx (-5864699/2000000000) (5864699/2000000000) pt165.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1031288043/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3993002773/10000000000) := sin_encl2 _ (3645/1024) (iadd (-1031288043/2500000000) (-3993002773/10000000000) (imul_py (-63423913/156250000) (-4059024513/10000000000) pt165.2 hd20.1 (by norm_num)) (imul_nx (-3301087/500000000) (3301087/500000000) pt165.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1888885921/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-115932351/625000000) := imul_px (-1888885921/10000000000) (-115932351/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-424932781/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-40653419/500000000) := imul_px (-424932781/5000000000) (-40653419/500000000) hp20 hs20 (by norm_num)
  have hS20 : (-2154665303/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20891316429/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (3502376813/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (14353079131/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (842163/4194304) := rpow_mid 21 (by norm_num) rp267 rp268 h1 h2
  have hx21 : (3785849/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3800967/1048576) := imul_nn (3785849/1048576) (3800967/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7409/2048) (7559/1048576) (by norm_num) hx21
  have hc21 : (-1115125823/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8854699357/10000000000) := cos_encl2 _ (7409/2048) (isub (-1115125823/1250000000) (-8854699357/10000000000) (imul_py (-4443984221/5000000000) (-8887737499/10000000000) pt166.1 hd21.1 (by norm_num)) (imul_nx (-16519071/5000000000) (16519071/5000000000) pt166.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-929417153/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1129705769/2500000000) := sin_encl2 _ (7409/2048) (iadd (-929417153/2000000000) (-1129705769/2500000000) (imul_py (-4583013963/10000000000) (-2291447439/5000000000) pt166.2 hd21.1 (by norm_num)) (imul_nx (-32035901/5000000000) (32035901/5000000000) pt166.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-895612439/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-878444851/5000000000) := imul_px (-895612439/5000000000) (-878444851/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-933075831/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-179318877/2000000000) := imul_px (-933075831/10000000000) (-179318877/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-5834469477/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-22648206131/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (27085938673/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (27809563877/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3287017/16777216) := rpow_mid 22 (by norm_num) rp271 rp272 h1 h2
  have hx22 : (1921741/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1929523/524288) := imul_nn (1921741/524288) (1929523/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3761/1024) (3891/524288) (by norm_num) hx22
  have hc22 : (-8659298373/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4291931761/5000000000) := cos_encl2 _ (3761/1024) (isub (-8659298373/10000000000) (-4291931761/5000000000) (imul_py (-4310849833/5000000000) (-8621462229/10000000000) pt167.1 hd22.1 (by norm_num)) (imul_nx (-37598707/10000000000) (37598707/10000000000) pt167.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-160318039/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5002065949/10000000000) := sin_encl2 _ (3761/1024) (iadd (-160318039/312500000) (-5002065949/10000000000) (imul_py (-5066191359/10000000000) (-2533025919/5000000000) pt167.2 hd22.1 (by norm_num)) (imul_nx (-63985889/10000000000) (63985889/10000000000) pt167.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1696542559/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-207697071/1250000000) := imul_px (-1696542559/10000000000) (-207697071/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-1005111923/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-484124401/5000000000) := imul_px (-1005111923/10000000000) (-484124401/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-25034420467/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-24309782699/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (104323307/40000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (1073652603/400000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (142440133/125000000) (11832675299/10000000000) hM hS22 (by norm_num)
  have e2 := imul_nn (30930230473/10000000000) (15978970381/5000000000) hT hI22 (by norm_num)
  have e3 := icmul (-18661968149/5000000000) (-2284667781/625000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (1000300963/2000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (1447186313/2000000000) := iadd (1000300963/2000000000) (1447186313/2000000000) (iadd (42325441113/10000000000) (43790616061/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-29806606869/10000000000) (-28829882919/10000000000) hT hS22 (by norm_num)
  have f2 := imul_py (-12686715329/10000000000) (-12225387539/10000000000) hM hI22 (by norm_num)
  have f3 := icmul (-11056231153/5000000000) (-5325368411/2500000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (1860127157/5000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (1492323679/2500000000) := isub (1860127157/5000000000) (1492323679/2500000000) (isub (-1758121933/1000000000) (-1614316759/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1000300963/2000000000)^2 ≤ PRe 22 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1860127157/5000000000)^2 ≤ PIm 22 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 22 σ t (135/256) (17/32) (381/320) (3287017/16777216) (1000300963/2000000000) (1860127157/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (189/160) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  rcases le_total σ (67/128) with g1 | g1
  · 
    rcases le_total t (759/640) with g2 | g2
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
    rcases le_total t (759/640) with g5 | g5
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

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (189/160) ≤ |s.im| → |s.im| ≤ (381/320) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c80
end EM

#print axioms EM.RB_T120_c80.zeta_ne_zero_rect
