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

namespace RB_T120_c82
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

theorem pt0 : ((864027893/1250000000) ≤ Real.cos (827/1024) ∧ Real.cos (827/1024) ≤ (1382444629/2000000000)) ∧ ((3613210871/5000000000) ≤ Real.sin (827/1024) ∧ Real.sin (827/1024) ≤ (7226421743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 69 128 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 68 128 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2869210267/10000000000) ≤ Real.cos (2621/2048) ∧ Real.cos (2621/2048) ≤ (717302567/2500000000)) ∧ ((1197442799/1250000000) ≤ Real.sin (2621/2048) ∧ Real.sin (2621/2048) ≤ (9579542393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 69 128 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 68 128 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-109839049/2500000000) ≤ Real.cos (3307/2048) ∧ Real.cos (3307/2048) ≤ (-87871239/2000000000)) ∧ ((2497585911/2500000000) ≤ Real.sin (3307/2048) ∧ Real.sin (3307/2048) ≤ (1998068729/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 69 128 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 68 128 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-747669021/2500000000) ≤ Real.cos (3839/2048) ∧ Real.cos (3839/2048) ≤ (-2990676083/10000000000)) ∧ ((2385579811/2500000000) ≤ Real.sin (3839/2048) ∧ Real.sin (3839/2048) ≤ (1908463849/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 69 128 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 68 128 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-987014597/2000000000) ≤ Real.cos (2137/1024) ∧ Real.cos (2137/1024) ≤ (-616884123/1250000000)) ∧ ((8697416549/10000000000) ≤ Real.sin (2137/1024) ∧ Real.sin (2137/1024) ≤ (173948331/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 69 128 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 68 128 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3205018481/5000000000) ≤ Real.cos (2321/1024) ∧ Real.cos (2321/1024) ≤ (-6410036961/10000000000)) ∧ ((1918844479/2500000000) ≤ Real.sin (2321/1024) ∧ Real.sin (2321/1024) ≤ (7675377917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 69 128 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 68 128 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-376156823/500000000) ≤ Real.cos (4961/2048) ∧ Real.cos (4961/2048) ≤ (-7523136459/10000000000)) ∧ ((6588051139/10000000000) ≤ Real.sin (4961/2048) ∧ Real.sin (4961/2048) ≤ (329402557/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 69 128 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 68 128 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-8353526489/10000000000) ≤ Real.cos (2621/1024) ∧ Real.cos (2621/1024) ≤ (-1044190811/1250000000)) ∧ ((5497144277/10000000000) ≤ Real.sin (2621/1024) ∧ Real.sin (2621/1024) ≤ (2748572139/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 69 128 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 68 128 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8962904371/10000000000) ≤ Real.cos (5493/2048) ∧ Real.cos (5493/2048) ≤ (-896290437/1000000000)) ∧ ((2217337663/5000000000) ≤ Real.sin (5493/2048) ∧ Real.sin (5493/2048) ≤ (4434675327/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 69 128 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 68 128 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4699218419/5000000000) ≤ Real.cos (715/256) ∧ Real.cos (715/256) ≤ (-9398436837/10000000000)) ∧ ((3416048157/10000000000) ≤ Real.sin (715/256) ∧ Real.sin (715/256) ≤ (1708024079/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (69/128) 69 128 (1151553/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 68 128 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9696352577/10000000000) ≤ Real.cos (741/256) ∧ Real.cos (741/256) ≤ (-151505509/156250000)) ∧ ((97822261/400000000) ≤ Real.sin (741/256) ∧ Real.sin (741/256) ≤ (1222778263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (69/128) 69 128 (1098787/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 68 128 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4940980619/5000000000) ≤ Real.cos (6119/2048) ∧ Real.cos (6119/2048) ≤ (-9881961237/10000000000)) ∧ ((1531940631/10000000000) ≤ Real.sin (6119/2048) ∧ Real.sin (6119/2048) ≤ (191492579/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (69/128) 69 128 (4209539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 68 128 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-997731237/1000000000) ≤ Real.cos (787/256) ∧ Real.cos (787/256) ≤ (-9977312369/10000000000)) ∧ ((1051921/15625000) ≤ Real.sin (787/256) ∧ Real.sin (787/256) ≤ (673229441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (69/128) 69 128 (252793/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 68 128 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-399967721/400000000) ≤ Real.cos (1615/512) ∧ Real.cos (1615/512) ≤ (-156237391/156250000)) ∧ ((-127038797/10000000000) ≤ Real.sin (1615/512) ∧ Real.sin (1615/512) ≤ (-31759699/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (69/128) 69 128 (3897023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 68 128 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9961393227/10000000000) ≤ Real.cos (3307/1024) ∧ Real.cos (3307/1024) ≤ (-4980696613/5000000000)) ∧ ((-219465969/2500000000) ≤ Real.sin (3307/1024) ∧ Real.sin (3307/1024) ≤ (-7022911/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (69/128) 69 128 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 68 128 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-987433513/1000000000) ≤ Real.cos (6759/2048) ∧ Real.cos (6759/2048) ≤ (-9874335129/10000000000)) ∧ ((-1580349881/10000000000) ≤ Real.sin (6759/2048) ∧ Real.sin (6759/2048) ≤ (-39508747/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (69/128) 69 128 (3642761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (465537/2097152) :=
  rpow_hi 17 (by norm_num) (17/32) 68 128 (465537/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4873851631/5000000000) ≤ Real.cos (6895/2048) ∧ Real.cos (6895/2048) ≤ (-9747703261/10000000000)) ∧ ((-174383/781250) ≤ Real.sin (6895/2048) ∧ Real.sin (6895/2048) ≤ (-2232102399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (69/128) 69 128 (441529/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1806453/8388608) :=
  rpow_hi 18 (by norm_num) (17/32) 68 128 (1806453/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9587869191/10000000000) ≤ Real.cos (439/128) ∧ Real.cos (439/128) ≤ (-958786919/1000000000)) ∧ ((-2774669/9765625) ≤ Real.sin (439/128) ∧ Real.sin (439/128) ≤ (-568252211/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (69/128) 69 128 (3430769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (219413/1048576) :=
  rpow_hi 19 (by norm_num) (17/32) 68 128 (219413/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9400042923/10000000000) ≤ Real.cos (7147/2048) ∧ Real.cos (7147/2048) ≤ (-4700021461/5000000000)) ∧ ((-42645327/125000000) ≤ Real.sin (7147/2048) ∧ Real.sin (7147/2048) ≤ (-3411626159/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (69/128) 69 128 (3337207/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3416237/16777216) :=
  rpow_hi 20 (by norm_num) (17/32) 68 128 (3416237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-9191835199/10000000000) ≤ Real.cos (7263/2048) ∧ Real.cos (7263/2048) ≤ (-4595917599/5000000000)) ∧ ((-3938294769/10000000000) ≤ Real.sin (7263/2048) ∧ Real.sin (7263/2048) ≤ (-246143423/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (69/128) 69 128 (3250579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3328827/16777216) :=
  rpow_hi 21 (by norm_num) (17/32) 68 128 (3328827/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-8964989731/10000000000) ≤ Real.cos (3687/1024) ∧ Real.cos (3687/1024) ≤ (-896498973/1000000000)) ∧ ((-4430458117/10000000000) ≤ Real.sin (3687/1024) ∧ Real.sin (3687/1024) ≤ (-1107614529/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (69/128) 69 128 (3170077/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3247567/16777216) :=
  rpow_hi 22 (by norm_num) (17/32) 68 128 (3247567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-4361887967/5000000000) ≤ Real.cos (935/256) ∧ Real.cos (935/256) ≤ (-8723775933/10000000000)) ∧ ((-1222081561/2500000000) ≤ Real.sin (935/256) ∧ Real.sin (935/256) ≤ (-4888326243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (69/128) 69 128 (1547509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3171775/16777216) :=
  rpow_hi 23 (by norm_num) (17/32) 68 128 (3171775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-1693919511/2000000000) ≤ Real.cos (3791/1024) ∧ Real.cos (3791/1024) ≤ (-4234798777/5000000000)) ∧ ((-5316570067/10000000000) ≤ Real.sin (3791/1024) ∧ Real.sin (3791/1024) ≤ (-2658285033/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (69/128) 69 128 (3024819/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1550433/8388608) :=
  rpow_hi 24 (by norm_num) (17/32) 68 128 (1550433/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-4104191711/5000000000) ≤ Real.cos (7679/2048) ∧ Real.cos (7679/2048) ≤ (-8208383421/10000000000)) ∧ ((-5711605869/10000000000) ≤ Real.sin (7679/2048) ∧ Real.sin (7679/2048) ≤ (-1427901467/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (69/128) 69 128 (2958983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3034343/16777216) :=
  rpow_hi 25 (by norm_num) (17/32) 68 128 (3034343/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-7937677027/10000000000) ≤ Real.cos (7773/2048) ∧ Real.cos (7773/2048) ≤ (-3968838513/5000000000)) ∧ ((-3041105203/5000000000) ≤ Real.sin (7773/2048) ∧ Real.sin (7773/2048) ≤ (-1216442081/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (69/128) 69 128 (362135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2971773/16777216) :=
  rpow_hi 26 (by norm_num) (17/32) 68 128 (2971773/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-3831407531/5000000000) ≤ Real.cos (7863/2048) ∧ Real.cos (7863/2048) ≤ (-7662815061/10000000000)) ∧ ((-803131229/1250000000) ≤ Real.sin (7863/2048) ∧ Real.sin (7863/2048) ≤ (-6425049831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (69/128) 69 128 (177421/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (182049/1048576) :=
  rpow_hi 27 (by norm_num) (17/32) 68 128 (182049/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-3693168677/5000000000) ≤ Real.cos (7949/2048) ∧ Real.cos (7949/2048) ≤ (-7386337353/10000000000)) ∧ ((-3370534843/5000000000) ≤ Real.sin (7949/2048) ∧ Real.sin (7949/2048) ≤ (-1348213937/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (69/128) 69 128 (1391813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (357131/2097152) :=
  rpow_hi 28 (by norm_num) (17/32) 68 128 (357131/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-1775928401/2500000000) ≤ Real.cos (8033/2048) ∧ Real.cos (8033/2048) ≤ (-7103713603/10000000000)) ∧ ((-35191353/50000000) ≤ Real.sin (8033/2048) ∧ Real.sin (8033/2048) ≤ (-7038270599/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (69/128) 69 128 (2731465/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (350535/2097152) :=
  rpow_hi 29 (by norm_num) (17/32) 68 128 (350535/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-6819861753/10000000000) ≤ Real.cos (4057/1024) ∧ Real.cos (4057/1024) ≤ (-852482719/1250000000)) ∧ ((-91420633/125000000) ≤ Real.sin (4057/1024) ∧ Real.sin (4057/1024) ≤ (-7313650639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (167625/1048576) ≤ (((30:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (69/128) 69 128 (167625/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1377113/8388608) :=
  rpow_hi 30 (by norm_num) (17/32) 68 128 (1377113/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-6536436209/10000000000) ≤ Real.cos (4) ∧ Real.cos (4) ≤ (-408527263/625000000)) ∧ ((-3784012477/5000000000) ≤ Real.sin (4) ∧ Real.sin (4) ≤ (-7568024953/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (1317505/8388608) ≤ (((31:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (69/128) 69 128 (1317505/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (338333/2097152) :=
  rpow_hi 31 (by norm_num) (17/32) 68 128 (338333/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-3125577911/5000000000) ≤ Real.cos (2067/512) ∧ Real.cos (2067/512) ≤ (-6251155821/10000000000)) ∧ ((-195133049/250000000) ≤ Real.sin (2067/512) ∧ Real.sin (2067/512) ≤ (-7805321959/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2590297/16777216) ≤ (((32:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 32 (by norm_num) (69/128) 69 128 (2590297/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2661395/16777216) :=
  rpow_hi 32 (by norm_num) (17/32) 68 128 (2661395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-2984513481/5000000000) ≤ Real.cos (8341/2048) ∧ Real.cos (8341/2048) ≤ (-5969026961/10000000000)) ∧ ((-4011568183/5000000000) ≤ Real.sin (8341/2048) ∧ Real.sin (8341/2048) ≤ (-1604627273/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (636921/4194304) ≤ (((33:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 33 (by norm_num) (69/128) 69 128 (636921/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((33:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1309121/8388608) :=
  rpow_hi 33 (by norm_num) (17/32) 68 128 (1309121/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-5687350201/10000000000) ≤ Real.cos (2103/512) ∧ Real.cos (2103/512) ≤ (-28436751/50000000)) ∧ ((-32129719/39062500) ≤ Real.sin (2103/512) ∧ Real.sin (2103/512) ≤ (-8225208063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (2507013/16777216) ≤ (((34:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 34 (by norm_num) (69/128) 69 128 (2507013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((34:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1288523/8388608) :=
  rpow_hi 34 (by norm_num) (17/32) 68 128 (1288523/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-5402948093/10000000000) ≤ Real.cos (4241/1024) ∧ Real.cos (4241/1024) ≤ (-1350737023/2500000000)) ∧ ((-8414757983/10000000000) ≤ Real.sin (4241/1024) ∧ Real.sin (4241/1024) ≤ (-4207378991/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (2468143/16777216) ≤ (((35:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 35 (by norm_num) (69/128) 69 128 (2468143/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((35:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (39651/262144) :=
  rpow_hi 35 (by norm_num) (17/32) 68 128 (39651/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-2562409339/5000000000) ≤ Real.cos (8549/2048) ∧ Real.cos (8549/2048) ≤ (-5124818677/10000000000)) ∧ ((-4293490233/5000000000) ≤ Real.sin (8549/2048) ∧ Real.sin (8549/2048) ≤ (-1717396093/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (2430945/16777216) ≤ (((36:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 36 (by norm_num) (69/128) 69 128 (2430945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((36:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2499969/16777216) :=
  rpow_hi 36 (by norm_num) (17/32) 68 128 (2499969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-1212436871/2500000000) ≤ Real.cos (4307/1024) ∧ Real.cos (4307/1024) ≤ (-4849747483/10000000000)) ∧ ((-2186320387/2500000000) ≤ Real.sin (4307/1024) ∧ Real.sin (4307/1024) ≤ (-8745281547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (299413/2097152) ≤ (((37:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 37 (by norm_num) (69/128) 69 128 (299413/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((37:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (615961/4194304) :=
  rpow_hi 37 (by norm_num) (17/32) 68 128 (615961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-4574134067/10000000000) ≤ Real.cos (4339/1024) ∧ Real.cos (4339/1024) ≤ (-2287067033/5000000000)) ∧ ((-8892541681/10000000000) ≤ Real.sin (4339/1024) ∧ Real.sin (4339/1024) ≤ (-111156771/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (590279/4194304) ≤ (((38:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 38 (by norm_num) (69/128) 69 128 (590279/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((38:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2429183/16777216) :=
  rpow_hi 38 (by norm_num) (17/32) 68 128 (2429183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-4302871487/10000000000) ≤ Real.cos (2185/512) ∧ Real.cos (2185/512) ≤ (-2151435743/5000000000)) ∧ ((-9026920681/10000000000) ≤ Real.sin (2185/512) ∧ Real.sin (2185/512) ≤ (-225673017/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (2328285/16777216) ≤ (((39:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 39 (by norm_num) (69/128) 69 128 (2328285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((39:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (598973/4194304) :=
  rpow_hi 39 (by norm_num) (17/32) 68 128 (598973/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-403660229/1000000000) ≤ Real.cos (275/64) ∧ Real.cos (275/64) ≤ (-4036602289/10000000000)) ∧ ((-114363621/125000000) ≤ Real.sin (275/64) ∧ Real.sin (275/64) ≤ (-9149089679/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (2296725/16777216) ≤ (((40:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 40 (by norm_num) (69/128) 69 128 (2296725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((40:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2363883/16777216) :=
  rpow_hi 40 (by norm_num) (17/32) 68 128 (2363883/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-942847849/2500000000) ≤ Real.cos (8859/2048) ∧ Real.cos (8859/2048) ≤ (-754278279/2000000000)) ∧ ((-4630783059/5000000000) ≤ Real.sin (8859/2048) ∧ Real.sin (8859/2048) ≤ (-9261566117/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (566589/4194304) ≤ (((41:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 41 (by norm_num) (69/128) 69 128 (566589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((41:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (583269/4194304) :=
  rpow_hi 41 (by norm_num) (17/32) 68 128 (583269/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-1753811853/5000000000) ≤ Real.cos (8917/2048) ∧ Real.cos (8917/2048) ≤ (-701524741/2000000000)) ∧ ((-4682322499/5000000000) ≤ Real.sin (8917/2048) ∧ Real.sin (8917/2048) ≤ (-9364644997/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (1118553/8388608) ≤ (((42:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 42 (by norm_num) (69/128) 69 128 (1118553/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((42:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2303399/16777216) :=
  rpow_hi 42 (by norm_num) (17/32) 68 128 (2303399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((6891022353/10000000000) ≤ Real.cos (415/512) ∧ Real.cos (415/512) ≤ (3445511177/5000000000)) ∧ ((3623320677/5000000000) ≤ Real.sin (415/512) ∧ Real.sin (415/512) ≤ (1449328271/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((141120057/500000000) ≤ Real.cos (2631/2048) ∧ Real.cos (2631/2048) ≤ (2822401141/10000000000)) ∧ ((1918687591/2000000000) ≤ Real.sin (2631/2048) ∧ Real.sin (2631/2048) ≤ (2398359489/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-251381093/5000000000) ≤ Real.cos (415/256) ∧ Real.cos (415/256) ≤ (-100552437/2000000000)) ∧ ((1248419189/1250000000) ≤ Real.sin (415/256) ∧ Real.sin (415/256) ≤ (9987353513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-3065133427/10000000000) ≤ Real.cos (3855/2048) ∧ Real.cos (3855/2048) ≤ (-1532566713/5000000000)) ∧ ((4759331809/5000000000) ≤ Real.sin (3855/2048) ∧ Real.sin (3855/2048) ≤ (9518663619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-626415441/1250000000) ≤ Real.cos (1073/512) ∧ Real.cos (1073/512) ≤ (-5011323527/10000000000)) ∧ ((4326853259/5000000000) ≤ Real.sin (1073/512) ∧ Real.sin (1073/512) ≤ (8653706519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((-810120901/1250000000) ≤ Real.cos (4661/2048) ∧ Real.cos (4661/2048) ≤ (-6480967207/10000000000)) ∧ ((1903895087/2500000000) ≤ Real.sin (4661/2048) ∧ Real.sin (4661/2048) ≤ (7615580349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-3793556573/5000000000) ≤ Real.cos (4981/2048) ∧ Real.cos (4981/2048) ≤ (-1517422629/2000000000)) ∧ ((6514270037/10000000000) ≤ Real.sin (4981/2048) ∧ Real.sin (4981/2048) ≤ (3257135019/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-8409453551/10000000000) ≤ Real.cos (5263/2048) ∧ Real.cos (5263/2048) ≤ (-168189071/200000000)) ∧ ((5411200511/10000000000) ≤ Real.sin (5263/2048) ∧ Real.sin (5263/2048) ≤ (10568751/19531250)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((-4505012219/5000000000) ≤ Real.cos (5515/2048) ∧ Real.cos (5515/2048) ≤ (-9010024437/10000000000)) ∧ ((271133757/625000000) ≤ Real.sin (5515/2048) ∧ Real.sin (5515/2048) ≤ (4338140113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-4718103589/5000000000) ≤ Real.cos (5743/2048) ∧ Real.cos (5743/2048) ≤ (-9436207177/10000000000)) ∧ ((662057221/2000000000) ≤ Real.sin (5743/2048) ∧ Real.sin (5743/2048) ≤ (1655143053/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((-4862172499/5000000000) ≤ Real.cos (93/32) ∧ Real.cos (93/32) ≤ (-9724344997/10000000000)) ∧ ((2331762073/10000000000) ≤ Real.sin (93/32) ∧ Real.sin (93/32) ≤ (1165881037/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-9899924967/10000000000) ≤ Real.cos (3) ∧ Real.cos (3) ≤ (-4949962483/5000000000)) ∧ ((17640001/125000000) ≤ Real.sin (3) ∧ Real.sin (3) ≤ (1411200081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((-499239347/500000000) ≤ Real.cos (6321/2048) ∧ Real.cos (6321/2048) ≤ (-9984786939/10000000000)) ∧ ((275694471/5000000000) ≤ Real.sin (6321/2048) ∧ Real.sin (6321/2048) ≤ (551388943/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-2499193623/2500000000) ≤ Real.cos (3243/1024) ∧ Real.cos (3243/1024) ≤ (-9996774491/10000000000)) ∧ ((-25396803/1000000000) ≤ Real.sin (3243/1024) ∧ Real.sin (3243/1024) ≤ (-253968029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-4974477247/5000000000) ≤ Real.cos (6641/2048) ∧ Real.cos (6641/2048) ≤ (-9948954493/10000000000)) ∧ ((-201822149/2000000000) ≤ Real.sin (6641/2048) ∧ Real.sin (6641/2048) ≤ (-126138843/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-492632147/500000000) ≤ Real.cos (3393/1024) ∧ Real.cos (3393/1024) ≤ (-9852642939/10000000000)) ∧ ((-1710387997/10000000000) ≤ Real.sin (3393/1024) ∧ Real.sin (3393/1024) ≤ (-427596999/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((-9716276181/10000000000) ≤ Real.cos (6923/2048) ∧ Real.cos (6923/2048) ≤ (-485813809/500000000)) ∧ ((-118257951/500000000) ≤ Real.sin (6923/2048) ∧ Real.sin (6923/2048) ≤ (-2365159019/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-9546676619/10000000000) ≤ Real.cos (7053/2048) ∧ Real.cos (7053/2048) ≤ (-4773338309/5000000000)) ∧ ((-1488368699/5000000000) ≤ Real.sin (7053/2048) ∧ Real.sin (7053/2048) ≤ (-2976737397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((-1870504507/2000000000) ≤ Real.cos (7175/2048) ∧ Real.cos (7175/2048) ≤ (-4676261267/5000000000)) ∧ ((-1769909761/5000000000) ≤ Real.sin (7175/2048) ∧ Real.sin (7175/2048) ≤ (-3539819521/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((-9135148681/10000000000) ≤ Real.cos (1823/512) ∧ Real.cos (1823/512) ≤ (-228378717/250000000)) ∧ ((-2034026707/5000000000) ≤ Real.sin (1823/512) ∧ Real.sin (1823/512) ≤ (-4068053413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((-4449565471/5000000000) ≤ Real.cos (1851/512) ∧ Real.cos (1851/512) ≤ (-8899130941/10000000000)) ∧ ((-912260237/2000000000) ≤ Real.sin (1851/512) ∧ Real.sin (1851/512) ≤ (-71270331/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-865123621/1000000000) ≤ Real.cos (3755/1024) ∧ Real.cos (3755/1024) ≤ (-8651236209/10000000000)) ∧ ((-501558691/1000000000) ≤ Real.sin (3755/1024) ∧ Real.sin (3755/1024) ≤ (-5015586909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-8390812223/10000000000) ≤ Real.cos (1903/512) ∧ Real.cos (1903/512) ≤ (-4195406111/5000000000)) ∧ ((-1360015401/2500000000) ≤ Real.sin (1903/512) ∧ Real.sin (1903/512) ≤ (-5440061603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((-8120991417/10000000000) ≤ Real.cos (3855/1024) ∧ Real.cos (3855/1024) ≤ (-1015123927/1250000000)) ∧ ((-2917597403/5000000000) ≤ Real.sin (3855/1024) ∧ Real.sin (3855/1024) ≤ (-1167038961/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((-784470651/1000000000) ≤ Real.cos (1951/512) ∧ Real.cos (1951/512) ≤ (-7844706509/10000000000)) ∧ ((-6201659437/10000000000) ≤ Real.sin (1951/512) ∧ Real.sin (1951/512) ≤ (-1550414859/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((-7564686767/10000000000) ≤ Real.cos (3947/1024) ∧ Real.cos (3947/1024) ≤ (-3782343383/5000000000)) ∧ ((-6540299239/10000000000) ≤ Real.sin (3947/1024) ∧ Real.sin (3947/1024) ≤ (-3270149619/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((-7280110791/10000000000) ≤ Real.cos (7981/2048) ∧ Real.cos (7981/2048) ≤ (-728011079/1000000000)) ∧ ((-6855653643/10000000000) ≤ Real.sin (7981/2048) ∧ Real.sin (7981/2048) ≤ (-3427826821/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((-3496438983/5000000000) ≤ Real.cos (8065/2048) ∧ Real.cos (8065/2048) ≤ (-1398575593/2000000000)) ∧ ((-3574201231/5000000000) ≤ Real.sin (8065/2048) ∧ Real.sin (8065/2048) ≤ (-7148402461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((-1340226923/2000000000) ≤ Real.cos (8147/2048) ∧ Real.cos (8147/2048) ≤ (-3350567307/5000000000)) ∧ ((-1484517361/2000000000) ≤ Real.sin (8147/2048) ∧ Real.sin (8147/2048) ≤ (-1855646701/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-6413647237/10000000000) ≤ Real.cos (8225/2048) ∧ Real.cos (8225/2048) ≤ (-1603411809/2500000000)) ∧ ((-7672361379/10000000000) ≤ Real.sin (8225/2048) ∧ Real.sin (8225/2048) ≤ (-3836180689/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((-95696569/156250000) ≤ Real.cos (8301/2048) ∧ Real.cos (8301/2048) ≤ (-1224916083/2000000000)) ∧ ((-7905030977/10000000000) ≤ Real.sin (8301/2048) ∧ Real.sin (8301/2048) ≤ (-123516109/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((-1458753483/2500000000) ≤ Real.cos (8375/2048) ∧ Real.cos (8375/2048) ≤ (-5835013931/10000000000)) ∧ ((-4060560689/5000000000) ≤ Real.sin (8375/2048) ∧ Real.sin (8375/2048) ≤ (-8121121377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((-1110004287/2000000000) ≤ Real.cos (4223/1024) ∧ Real.cos (4223/1024) ≤ (-2775010717/5000000000)) ∧ ((-8318489171/10000000000) ≤ Real.sin (4223/1024) ∧ Real.sin (4223/1024) ≤ (-831848917/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((-2631255919/5000000000) ≤ Real.cos (2129/512) ∧ Real.cos (2129/512) ≤ (-5262511837/10000000000)) ∧ ((-8503291667/10000000000) ≤ Real.sin (2129/512) ∧ Real.sin (2129/512) ≤ (-4251645833/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((-124539043/250000000) ≤ Real.cos (8583/2048) ∧ Real.cos (8583/2048) ≤ (-4981561719/10000000000)) ∧ ((-4335436623/5000000000) ≤ Real.sin (8583/2048) ∧ Real.sin (8583/2048) ≤ (-1734174649/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((-2349795533/5000000000) ≤ Real.cos (8649/2048) ∧ Real.cos (8649/2048) ≤ (-939918213/2000000000)) ∧ ((-4413440943/5000000000) ≤ Real.sin (8649/2048) ∧ Real.sin (8649/2048) ≤ (-1765376377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((-884300273/2000000000) ≤ Real.cos (8713/2048) ∧ Real.cos (8713/2048) ≤ (-1105375341/2500000000)) ∧ ((-4484705277/5000000000) ≤ Real.sin (8713/2048) ∧ Real.sin (8713/2048) ≤ (-8969410553/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((-4147981993/10000000000) ≤ Real.cos (8775/2048) ∧ Real.cos (8775/2048) ≤ (-518497749/1250000000)) ∧ ((-9099134321/10000000000) ≤ Real.sin (8775/2048) ∧ Real.sin (8775/2048) ≤ (-113739179/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((-387516311/1000000000) ≤ Real.cos (2209/512) ∧ Real.cos (2209/512) ≤ (-3875163109/10000000000)) ∧ ((-9218628471/10000000000) ≤ Real.sin (2209/512) ∧ Real.sin (2209/512) ≤ (-921862847/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((-1804008083/5000000000) ≤ Real.cos (8895/2048) ∧ Real.cos (8895/2048) ≤ (-721603233/2000000000)) ∧ ((-4663212931/5000000000) ≤ Real.sin (8895/2048) ∧ Real.sin (8895/2048) ≤ (-9326425861/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((-1673539483/5000000000) ≤ Real.cos (1119/256) ∧ Real.cos (1119/256) ≤ (-669415793/2000000000)) ∧ ((-9423219323/10000000000) ≤ Real.sin (1119/256) ∧ Real.sin (1119/256) ≤ (-4711609661/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((-3083549213/10000000000) ≤ Real.cos (9009/2048) ∧ Real.cos (9009/2048) ≤ (-770887303/2500000000)) ∧ ((-4756356911/5000000000) ≤ Real.sin (9009/2048) ∧ Real.sin (9009/2048) ≤ (-9512713821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (2208909/16777216) ≤ (((43:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 43 (by norm_num) (69/128) 69 128 (2208909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((43:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (71087/524288) :=
  rpow_hi 43 (by norm_num) (17/32) 68 128 (71087/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 70 128 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 69 128 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 70 128 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 69 128 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 70 128 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 69 128 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 70 128 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 69 128 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 70 128 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 69 128 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 70 128 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 69 128 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 70 128 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((14:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4044693/16777216) :=
  rpow_hi 14 (by norm_num) (69/128) 69 128 (4044693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 70 128 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((15:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (974257/4194304) :=
  rpow_hi 15 (by norm_num) (69/128) 69 128 (974257/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 70 128 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((16:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 16 (by norm_num) (69/128) 69 128 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (35/64) 70 128 (3563017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((17:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1821383/8388608) :=
  rpow_hi 17 (by norm_num) (69/128) 69 128 (1821383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (35/64) 70 128 (3453365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((18:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3532237/16777216) :=
  rpow_hi 18 (by norm_num) (69/128) 69 128 (3532237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt201 : ((1373242671/2000000000) ≤ Real.cos (1667/2048) ∧ Real.cos (1667/2048) ≤ (1716553339/2500000000)) ∧ ((3635076139/5000000000) ≤ Real.sin (1667/2048) ∧ Real.sin (1667/2048) ≤ (7270152279/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt202 : ((1385416711/5000000000) ≤ Real.cos (1321/1024) ∧ Real.cos (1321/1024) ≤ (2770833423/10000000000)) ∧ ((1921691777/2000000000) ≤ Real.sin (1321/1024) ∧ Real.sin (1321/1024) ≤ (4804229443/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt203 : ((-35688927/625000000) ≤ Real.cos (1667/1024) ∧ Real.cos (1667/1024) ≤ (-571022831/10000000000)) ∧ ((4991841667/5000000000) ≤ Real.sin (1667/1024) ∧ Real.sin (1667/1024) ≤ (1996736667/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt204 : ((-626953473/2000000000) ≤ Real.cos (1935/1024) ∧ Real.cos (1935/1024) ≤ (-783691841/2500000000)) ∧ ((4747979401/5000000000) ≤ Real.sin (1935/1024) ∧ Real.sin (1935/1024) ≤ (9495958803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt205 : ((-5082982581/10000000000) ≤ Real.cos (4309/2048) ∧ Real.cos (4309/2048) ≤ (-254149129/500000000)) ∧ ((2152952741/2500000000) ≤ Real.sin (4309/2048) ∧ Real.sin (4309/2048) ≤ (1722362193/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt206 : ((-51182341/78125000) ≤ Real.cos (585/256) ∧ Real.cos (585/256) ≤ (-6551339647/10000000000)) ∧ ((7555127319/10000000000) ≤ Real.sin (585/256) ∧ Real.sin (585/256) ≤ (188878183/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt207 : ((-3825183137/5000000000) ≤ Real.cos (5001/2048) ∧ Real.cos (5001/2048) ≤ (-7650366273/10000000000)) ∧ ((6439867691/10000000000) ≤ Real.sin (5001/2048) ∧ Real.sin (5001/2048) ≤ (1609966923/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt208 : ((-846449643/1000000000) ≤ Real.cos (1321/512) ∧ Real.cos (1321/512) ≤ (-8464496429/10000000000)) ∧ ((5324687803/10000000000) ≤ Real.sin (1321/512) ∧ Real.sin (1321/512) ≤ (1331171951/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt209 : ((-9056104807/10000000000) ≤ Real.cos (5537/2048) ∧ Real.cos (5537/2048) ≤ (-4528052403/5000000000)) ∧ ((848220861/2000000000) ≤ Real.sin (5537/2048) ∧ Real.sin (5537/2048) ≤ (2120552153/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt210 : ((-2368196851/2500000000) ≤ Real.cos (2883/1024) ∧ Real.cos (2883/1024) ≤ (-9472787403/10000000000)) ∧ ((3204106553/10000000000) ≤ Real.sin (2883/1024) ∧ Real.sin (2883/1024) ≤ (1602053277/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt211 : ((-9751001999/10000000000) ≤ Real.cos (747/256) ∧ Real.cos (747/256) ≤ (-4875500999/5000000000)) ∧ ((1108823703/5000000000) ≤ Real.sin (747/256) ∧ Real.sin (747/256) ≤ (2217647407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt212 : ((-9915782323/10000000000) ≤ Real.cos (771/256) ∧ Real.cos (771/256) ≤ (-4957891161/5000000000)) ∧ ((1295091091/10000000000) ≤ Real.sin (771/256) ∧ Real.sin (771/256) ≤ (323772773/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt213 : ((-124884671/125000000) ≤ Real.cos (3173/1024) ∧ Real.cos (3173/1024) ≤ (-9990773679/10000000000)) ∧ ((214733141/5000000000) ≤ Real.sin (3173/1024) ∧ Real.sin (3173/1024) ≤ (429466283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt214 : ((-9992744791/10000000000) ≤ Real.cos (407/128) ∧ Real.cos (407/128) ≤ (-999274479/1000000000)) ∧ ((-380856331/10000000000) ≤ Real.sin (407/128) ∧ Real.sin (407/128) ≤ (-38085633/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt215 : ((-4967393293/5000000000) ≤ Real.cos (1667/512) ∧ Real.cos (1667/512) ≤ (-1986957317/2000000000)) ∧ ((-45607289/400000000) ≤ Real.sin (1667/512) ∧ Real.sin (1667/512) ≤ (-71261389/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt216 : ((-2457309579/2500000000) ≤ Real.cos (6813/2048) ∧ Real.cos (6813/2048) ≤ (-1965847663/2000000000)) ∧ ((-46003221/250000000) ≤ Real.sin (6813/2048) ∧ Real.sin (6813/2048) ≤ (-1840128839/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt217 : ((-15129739/15625000) ≤ Real.cos (6951/2048) ∧ Real.cos (6951/2048) ≤ (-9683032959/10000000000)) ∧ ((-49955471/200000000) ≤ Real.sin (6951/2048) ∧ Real.sin (6951/2048) ≤ (-2497773549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt218 : ((-4752544043/5000000000) ≤ Real.cos (7081/2048) ∧ Real.cos (7081/2048) ≤ (-1901017617/2000000000)) ∧ ((-31069761/100000000) ≤ Real.sin (7081/2048) ∧ Real.sin (7081/2048) ≤ (-3106976099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt219 : ((-9301462191/10000000000) ≤ Real.cos (1801/512) ∧ Real.cos (1801/512) ≤ (-930146219/1000000000)) ∧ ((-1835946699/5000000000) ≤ Real.sin (1801/512) ∧ Real.sin (1801/512) ≤ (-3671893397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt220 : ((-1815326101/2000000000) ≤ Real.cos (7321/2048) ∧ Real.cos (7321/2048) ≤ (-1134578813/1250000000)) ∧ ((-1049249097/2500000000) ≤ Real.sin (7321/2048) ∧ Real.sin (7321/2048) ≤ (-4196996387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt221 : ((-1766730439/2000000000) ≤ Real.cos (7433/2048) ∧ Real.cos (7433/2048) ≤ (-4416826097/5000000000)) ∧ ((-1171713193/2500000000) ≤ Real.sin (7433/2048) ∧ Real.sin (7433/2048) ≤ (-4686852771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((-4288420083/5000000000) ≤ Real.cos (1885/512) ∧ Real.cos (1885/512) ≤ (-1715368033/2000000000)) ∧ ((-2570885683/5000000000) ≤ Real.sin (1885/512) ∧ Real.sin (1885/512) ≤ (-1028354273/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((-166150189/200000000) ≤ Real.cos (7643/2048) ∧ Real.cos (7643/2048) ≤ (-8307509449/10000000000)) ∧ ((-5566442917/10000000000) ≤ Real.sin (7643/2048) ∧ Real.sin (7643/2048) ≤ (-1391610729/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((-8031738763/10000000000) ≤ Real.cos (7741/2048) ∧ Real.cos (7741/2048) ≤ (-4015869381/5000000000)) ∧ ((-5957446807/10000000000) ≤ Real.sin (7741/2048) ∧ Real.sin (7741/2048) ≤ (-2978723403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((-7749938647/10000000000) ≤ Real.cos (7835/2048) ∧ Real.cos (7835/2048) ≤ (-3874969323/5000000000)) ∧ ((-631968757/1000000000) ≤ Real.sin (7835/2048) ∧ Real.sin (7835/2048) ≤ (-6319687569/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt226 : ((-466348459/625000000) ≤ Real.cos (3963/1024) ∧ Real.cos (3963/1024) ≤ (-7461575343/10000000000)) ∧ ((-66576943/100000000) ≤ Real.sin (3963/1024) ∧ Real.sin (3963/1024) ≤ (-6657694299/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((-1434421379/2000000000) ≤ Real.cos (8013/2048) ∧ Real.cos (8013/2048) ≤ (-3586053447/5000000000)) ∧ ((-6968563891/10000000000) ≤ Real.sin (8013/2048) ∧ Real.sin (8013/2048) ≤ (-696856389/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((-6876790943/10000000000) ≤ Real.cos (4049/1024) ∧ Real.cos (4049/1024) ≤ (-3438395471/5000000000)) ∧ ((-3630073909/5000000000) ≤ Real.sin (4049/1024) ∧ Real.sin (4049/1024) ≤ (-7260147817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((-3292171711/5000000000) ≤ Real.cos (8179/2048) ∧ Real.cos (8179/2048) ≤ (-6584343421/10000000000)) ∧ ((-3763190857/5000000000) ≤ Real.sin (8179/2048) ∧ Real.sin (8179/2048) ≤ (-7526381713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((-251567723/400000000) ≤ Real.cos (4129/1024) ∧ Real.cos (4129/1024) ≤ (-3144596537/5000000000)) ∧ ((-7774705813/10000000000) ≤ Real.sin (4129/1024) ∧ Real.sin (4129/1024) ≤ (-1943676453/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-5996414871/10000000000) ≤ Real.cos (4167/1024) ∧ Real.cos (4167/1024) ≤ (-599641487/1000000000)) ∧ ((-8002687593/10000000000) ≤ Real.sin (4167/1024) ∧ Real.sin (4167/1024) ≤ (-1000335949/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((-5703404203/10000000000) ≤ Real.cos (1051/256) ∧ Real.cos (1051/256) ≤ (-2851702101/5000000000)) ∧ ((-8214084277/10000000000) ≤ Real.sin (1051/256) ∧ Real.sin (1051/256) ≤ (-2053521069/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((-5411163053/10000000000) ≤ Real.cos (265/64) ∧ Real.cos (265/64) ≤ (-1352790763/2500000000)) ∧ ((-1681895531/2000000000) ≤ Real.sin (265/64) ∧ Real.sin (265/64) ≤ (-4204738827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((-2560312603/5000000000) ≤ Real.cos (4275/1024) ∧ Real.cos (4275/1024) ≤ (-1024125041/2000000000)) ∧ ((-1717896359/2000000000) ≤ Real.sin (4275/1024) ∧ Real.sin (4275/1024) ≤ (-4294740897/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-4832657617/10000000000) ≤ Real.cos (4309/1024) ∧ Real.cos (4309/1024) ≤ (-302041101/625000000)) ∧ ((-350189481/400000000) ≤ Real.sin (4309/1024) ∧ Real.sin (4309/1024) ≤ (-68396383/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((-2274031053/5000000000) ≤ Real.cos (2171/512) ∧ Real.cos (2171/512) ≤ (-909612421/2000000000)) ∧ ((-8905904283/10000000000) ≤ Real.sin (2171/512) ∧ Real.sin (2171/512) ≤ (-4452952141/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((-213378867/500000000) ≤ Real.cos (2187/512) ∧ Real.cos (2187/512) ≤ (-4267577339/10000000000)) ∧ ((-452182993/500000000) ≤ Real.sin (2187/512) ∧ Real.sin (2187/512) ≤ (-9043659859/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((-1995940529/5000000000) ≤ Real.cos (4405/1024) ∧ Real.cos (4405/1024) ≤ (-3991881057/10000000000)) ∧ ((-2292172627/2500000000) ≤ Real.sin (4405/1024) ∧ Real.sin (4405/1024) ≤ (-9168690507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-3717059977/10000000000) ≤ Real.cos (8871/2048) ∧ Real.cos (8871/2048) ≤ (-464632497/1250000000)) ∧ ((-9283505003/10000000000) ≤ Real.sin (8871/2048) ∧ Real.sin (8871/2048) ≤ (-4641752501/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((-3448109893/10000000000) ≤ Real.cos (4465/1024) ∧ Real.cos (4465/1024) ≤ (-862027473/2500000000)) ∧ ((-293335043/312500000) ≤ Real.sin (4465/1024) ∧ Real.sin (4465/1024) ≤ (-75093771/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((-25447423/80000000) ≤ Real.cos (2247/512) ∧ Real.cos (2247/512) ≤ (-1590463937/5000000000)) ∧ ((-474029793/500000000) ≤ Real.sin (2247/512) ∧ Real.sin (2247/512) ≤ (-9480595859/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((-291586577/1000000000) ≤ Real.cos (9045/2048) ∧ Real.cos (9045/2048) ≤ (-2915865769/10000000000)) ∧ ((-9565444413/10000000000) ≤ Real.sin (9045/2048) ∧ Real.sin (9045/2048) ≤ (-2391361103/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((6841324143/10000000000) ≤ Real.cos (837/1024) ∧ Real.cos (837/1024) ≤ (427582759/625000000)) ∧ ((1823394567/2500000000) ≤ Real.sin (837/1024) ∧ Real.sin (837/1024) ≤ (7293578269/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((1361942137/5000000000) ≤ Real.cos (663/512) ∧ Real.cos (663/512) ≤ (108955371/400000000)) ∧ ((9621873749/10000000000) ≤ Real.sin (663/512) ∧ Real.sin (663/512) ≤ (7697499/8000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((-158595973/2500000000) ≤ Real.cos (3347/2048) ∧ Real.cos (3347/2048) ≤ (-634383891/10000000000)) ∧ ((311870549/312500000) ≤ Real.sin (3347/2048) ∧ Real.sin (3347/2048) ≤ (9979857569/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((-3208858123/10000000000) ≤ Real.cos (1943/1024) ∧ Real.cos (1943/1024) ≤ (-1604429061/5000000000)) ∧ ((9471178889/10000000000) ≤ Real.sin (1943/1024) ∧ Real.sin (1943/1024) ≤ (947117889/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((-1288572851/2500000000) ≤ Real.cos (2163/1024) ∧ Real.cos (2163/1024) ≤ (-5154291403/10000000000)) ∧ ((4284661017/5000000000) ≤ Real.sin (2163/1024) ∧ Real.sin (2163/1024) ≤ (1713864407/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((-6617488243/10000000000) ≤ Real.cos (2349/1024) ∧ Real.cos (2349/1024) ≤ (-3308744121/5000000000)) ∧ ((7497256121/10000000000) ≤ Real.sin (2349/1024) ∧ Real.sin (2349/1024) ≤ (3748628061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((-1928222453/2500000000) ≤ Real.cos (5021/2048) ∧ Real.cos (5021/2048) ≤ (-7712889811/10000000000)) ∧ ((1591212799/2500000000) ≤ Real.sin (5021/2048) ∧ Real.sin (5021/2048) ≤ (6364851197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((-8518649337/10000000000) ≤ Real.cos (5305/2048) ∧ Real.cos (5305/2048) ≤ (-1064831167/1250000000)) ∧ ((5237615247/10000000000) ≤ Real.sin (5305/2048) ∧ Real.sin (5305/2048) ≤ (327350953/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((-9101140161/10000000000) ≤ Real.cos (5559/2048) ∧ Real.cos (5559/2048) ≤ (-28441063/31250000)) ∧ ((2071789551/5000000000) ≤ Real.sin (5559/2048) ∧ Real.sin (5559/2048) ≤ (4143579103/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((-4754086451/5000000000) ≤ Real.cos (5789/2048) ∧ Real.cos (5789/2048) ≤ (-9508172901/10000000000)) ∧ ((774380723/2500000000) ≤ Real.sin (5789/2048) ∧ Real.sin (5789/2048) ≤ (3097522893/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt253 : ((-122203999/125000000) ≤ Real.cos (375/128) ∧ Real.cos (375/128) ≤ (-9776319919/10000000000)) ∧ ((420645639/2000000000) ≤ Real.sin (375/128) ∧ Real.sin (375/128) ≤ (525807049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt254 : ((-9930852373/10000000000) ≤ Real.cos (6193/2048) ∧ Real.cos (6193/2048) ≤ (-2482713093/2500000000)) ∧ ((586977671/5000000000) ≤ Real.sin (6193/2048) ∧ Real.sin (6193/2048) ≤ (1173955343/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt255 : ((-4997710321/5000000000) ≤ Real.cos (1593/512) ∧ Real.cos (1593/512) ≤ (-9995420641/10000000000)) ∧ ((302599087/10000000000) ≤ Real.sin (1593/512) ∧ Real.sin (1593/512) ≤ (18912443/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt256 : ((-2496776143/2500000000) ≤ Real.cos (3269/1024) ∧ Real.cos (3269/1024) ≤ (-9987104571/10000000000)) ∧ ((-507683251/10000000000) ≤ Real.sin (3269/1024) ∧ Real.sin (3269/1024) ≤ (-2030733/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((-1239938927/1250000000) ≤ Real.cos (3347/1024) ∧ Real.cos (3347/1024) ≤ (-1983902283/2000000000)) ∧ ((-1266212177/10000000000) ≤ Real.sin (3347/1024) ∧ Real.sin (3347/1024) ≤ (-79138261/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((-9803162461/10000000000) ≤ Real.cos (6841/2048) ∧ Real.cos (6841/2048) ≤ (-490158123/500000000)) ∧ ((-394867359/2000000000) ≤ Real.sin (6841/2048) ∧ Real.sin (6841/2048) ≤ (-987168397/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((-9647979813/10000000000) ≤ Real.cos (6979/2048) ∧ Real.cos (6979/2048) ≤ (-2411994953/2500000000)) ∧ ((-657480301/2500000000) ≤ Real.sin (6979/2048) ∧ Real.sin (6979/2048) ≤ (-2629921203/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((-1182715361/1250000000) ≤ Real.cos (7109/2048) ∧ Real.cos (7109/2048) ≤ (-9461722887/10000000000)) ∧ ((-1618317027/5000000000) ≤ Real.sin (7109/2048) ∧ Real.sin (7109/2048) ≤ (-3236634053/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((-4624268421/5000000000) ≤ Real.cos (7233/2048) ∧ Real.cos (7233/2048) ≤ (-9248536841/10000000000)) ∧ ((-760646207/2000000000) ≤ Real.sin (7233/2048) ∧ Real.sin (7233/2048) ≤ (-1901615517/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((-1802835893/2000000000) ≤ Real.cos (7351/2048) ∧ Real.cos (7351/2048) ≤ (-1126772433/1250000000)) ∧ ((-4329499807/10000000000) ≤ Real.sin (7351/2048) ∧ Real.sin (7351/2048) ≤ (-2164749903/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((-8764051849/10000000000) ≤ Real.cos (7463/2048) ∧ Real.cos (7463/2048) ≤ (-1095506481/1250000000)) ∧ ((-4815744511/10000000000) ≤ Real.sin (7463/2048) ∧ Real.sin (7463/2048) ≤ (-481574451/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt264 : ((-2125150941/2500000000) ≤ Real.cos (3785/1024) ∧ Real.cos (3785/1024) ≤ (-8500603763/10000000000)) ∧ ((-2633426269/5000000000) ≤ Real.sin (3785/1024) ∧ Real.sin (3785/1024) ≤ (-5266852537/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt265 : ((-514067587/625000000) ≤ Real.cos (7673/2048) ∧ Real.cos (7673/2048) ≤ (-8225081391/10000000000)) ∧ ((-2843766697/5000000000) ≤ Real.sin (7673/2048) ∧ Real.sin (7673/2048) ≤ (-5687533393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt266 : ((-794064591/1000000000) ≤ Real.cos (1943/512) ∧ Real.cos (1943/512) ≤ (-7940645909/10000000000)) ∧ ((-6078333863/10000000000) ≤ Real.sin (1943/512) ∧ Real.sin (1943/512) ≤ (-3039166931/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt267 : ((-153067903/200000000) ≤ Real.cos (3933/1024) ∧ Real.cos (3933/1024) ≤ (-7653395149/10000000000)) ∧ ((-3218133881/5000000000) ≤ Real.sin (3933/1024) ∧ Real.sin (3933/1024) ≤ (-6436267761/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((-1839987191/2500000000) ≤ Real.cos (7957/2048) ∧ Real.cos (7957/2048) ≤ (-7359948763/10000000000)) ∧ ((-6769871063/10000000000) ≤ Real.sin (7957/2048) ∧ Real.sin (7957/2048) ≤ (-3384935531/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt269 : ((-7062352031/10000000000) ≤ Real.cos (8045/2048) ∧ Real.cos (8045/2048) ≤ (-706235203/1000000000)) ∧ ((-110621451/156250000) ≤ Real.sin (8045/2048) ∧ Real.sin (8045/2048) ≤ (-7079772863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((-3381258157/5000000000) ≤ Real.cos (4065/1024) ∧ Real.cos (4065/1024) ≤ (-6762516313/10000000000)) ∧ ((-3683353537/5000000000) ≤ Real.sin (4065/1024) ∧ Real.sin (4065/1024) ≤ (-7366707073/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((-6462219211/10000000000) ≤ Real.cos (2053/512) ∧ Real.cos (2053/512) ≤ (-646221921/1000000000)) ∧ ((-1526299091/2000000000) ≤ Real.sin (2053/512) ∧ Real.sin (2053/512) ≤ (-3815747727/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt272 : ((-1540776509/2500000000) ≤ Real.cos (8291/2048) ∧ Real.cos (8291/2048) ≤ (-1232621207/2000000000)) ∧ ((-7875031683/10000000000) ≤ Real.sin (8291/2048) ∧ Real.sin (8291/2048) ≤ (-3937515841/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt273 : ((-5862737533/10000000000) ≤ Real.cos (523/128) ∧ Real.cos (523/128) ≤ (-1465684383/2500000000)) ∧ ((-2025282521/2500000000) ≤ Real.sin (523/128) ∧ Real.sin (523/128) ≤ (-8101130083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt274 : ((-173945559/312500000) ≤ Real.cos (4221/1024) ∧ Real.cos (4221/1024) ≤ (-5566257887/10000000000)) ∧ ((-4153816713/5000000000) ≤ Real.sin (4221/1024) ∧ Real.sin (4221/1024) ≤ (-332305337/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt275 : ((-5270813323/10000000000) ≤ Real.cos (4257/1024) ∧ Real.cos (4257/1024) ≤ (-2635406661/5000000000)) ∧ ((-8498148441/10000000000) ≤ Real.sin (4257/1024) ∧ Real.sin (4257/1024) ≤ (-212453711/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt276 : ((-4977327301/10000000000) ≤ Real.cos (1073/256) ∧ Real.cos (1073/256) ≤ (-49773273/100000000)) ∧ ((-1734660923/2000000000) ≤ Real.sin (1073/256) ∧ Real.sin (1073/256) ≤ (-4336652307/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt277 : ((-2343328013/5000000000) ≤ Real.cos (2163/512) ∧ Real.cos (2163/512) ≤ (-187466241/400000000)) ∧ ((-441687829/500000000) ≤ Real.sin (2163/512) ∧ Real.sin (2163/512) ≤ (-8833756579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt278 : ((-879918047/2000000000) ≤ Real.cos (4359/1024) ∧ Real.cos (4359/1024) ≤ (-2199795117/5000000000)) ∧ ((-4490089247/5000000000) ≤ Real.sin (4359/1024) ∧ Real.sin (4359/1024) ≤ (-8980178493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt279 : ((-128512717/312500000) ≤ Real.cos (8783/2048) ∧ Real.cos (8783/2048) ≤ (-4112406943/10000000000)) ∧ ((-4557633957/5000000000) ≤ Real.sin (8783/2048) ∧ Real.sin (8783/2048) ≤ (-9115267913/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt280 : ((-3834614271/10000000000) ≤ Real.cos (8845/2048) ∧ Real.cos (8845/2048) ≤ (-383461427/1000000000)) ∧ ((-9235568927/10000000000) ≤ Real.sin (8845/2048) ∧ Real.sin (8845/2048) ≤ (-4617784463/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt281 : ((-444733907/1250000000) ≤ Real.cos (4453/1024) ∧ Real.cos (4453/1024) ≤ (-711574251/2000000000)) ∧ ((-1869134047/2000000000) ≤ Real.sin (4453/1024) ∧ Real.sin (4453/1024) ≤ (-4672835117/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt282 : ((-131303389/400000000) ≤ Real.cos (4483/1024) ∧ Real.cos (4483/1024) ≤ (-820646181/2500000000)) ∧ ((-4722939697/5000000000) ≤ Real.sin (4483/1024) ∧ Real.sin (4483/1024) ≤ (-9445879393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt283 : ((-753448483/2500000000) ≤ Real.cos (141/32) ∧ Real.cos (141/32) ≤ (-3013793931/10000000000)) ∧ ((-476752153/500000000) ≤ Real.sin (141/32) ∧ Real.sin (141/32) ≤ (-9535043059/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt284 : ((-85852543/312500000) ≤ Real.cos (9081/2048) ∧ Real.cos (9081/2048) ≤ (-21978251/80000000)) ∧ ((-9615219449/10000000000) ≤ Real.sin (9081/2048) ∧ Real.sin (9081/2048) ≤ (-1201902431/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt285 : ((-2483371/10000000) ≤ Real.cos (9137/2048) ∧ Real.cos (9137/2048) ≤ (-2483370999/10000000000)) ∧ ((-9686736731/10000000000) ≤ Real.sin (9137/2048) ∧ Real.sin (9137/2048) ≤ (-968673673/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp286 : (2181703/16777216) ≤ (((44:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 44 (by norm_num) (69/128) 69 128 (2181703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (((44:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2247171/16777216) :=
  rpow_hi 44 (by norm_num) (17/32) 68 128 (2247171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (35/64) 70 128 (1676375/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (((19:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1715387/8388608) :=
  rpow_hi 19 (by norm_num) (69/128) 69 128 (1715387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (35/64) 70 128 (3260009/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (((20:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (834303/4194304) :=
  rpow_hi 20 (by norm_num) (69/128) 69 128 (834303/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (35/64) 70 128 (3174175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (((21:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (406323/2097152) :=
  rpow_hi 21 (by norm_num) (69/128) 69 128 (406323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (35/64) 70 128 (3094441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (((22:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1585041/8388608) :=
  rpow_hi 22 (by norm_num) (69/128) 69 128 (1585041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (35/64) 70 128 (3020123/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (((23:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3095023/16777216) :=
  rpow_hi 23 (by norm_num) (69/128) 69 128 (3095023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (35/64) 70 128 (1475321/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (((24:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (378103/2097152) :=
  rpow_hi 24 (by norm_num) (69/128) 69 128 (378103/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (93/80) ≤ t) (h4 : t ≤ (747/640)) : ZC σ t := by
  refine ⟨42, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (747/640) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (848771/1048576) := imul_nn (844925/1048576) (848771/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (827/1024) (1923/1048576) (by norm_num) hx2
  have hc2 : (6898958871/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3462737897/5000000000) := cos_encl2 _ (827/1024) (isub (6898958871/10000000000) (3462737897/5000000000) (imul_nn (21600661/31250000) (1382444629/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-13252649/10000000000) (13252649/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3606866577/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3619549089/5000000000) := sin_encl2 _ (827/1024) (iadd (3606866577/5000000000) (3619549089/5000000000) (imul_nn (7226409589/10000000000) (7226421743/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2535287/2000000000) (2535287/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (189919457/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (299507389/625000000) := imul_nn (189919457/400000000) (299507389/625000000) hp2 hc2 (by norm_num)
  have hi2 : (310288731/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5009130829/10000000000) := imul_nn (310288731/625000000) (5009130829/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (589919457/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (924507389/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (310288731/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5009130829/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (669587/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (672365/524288) := imul_nn (669587/524288) (672365/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2621/2048) (1389/524288) (by norm_num) hx3
  have hc3 : (568764209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (144729471/500000000) := cos_encl2 _ (2621/2048) (isub (568764209/2000000000) (144729471/500000000) (imul_nn (2869200197/10000000000) (717302567/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1586197/625000000) (1586197/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9571907353/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9587143813/10000000000) := sin_encl2 _ (2621/2048) (iadd (9571907353/10000000000) (9587143813/10000000000) (imul_nn (9579508773/10000000000) (9579542393/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-380071/500000000) (380071/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (24576723/156250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1614791403/10000000000) := imul_nn (24576723/156250000) (1614791403/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5294197897/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (534833621/1000000000) := imul_nn (5294197897/10000000000) (534833621/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (16320896697/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16406909627/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10258817593/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10357467039/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1689703/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1696665/1048576) := imul_nn (1689703/1048576) (1696665/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3307/2048) (3481/1048576) (by norm_num) hx4
  have hc4 : (-472521543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-203094213/5000000000) := cos_encl2 _ (3307/2048) (isub (-472521543/10000000000) (-203094213/5000000000) (imul_py (-109839049/2500000000) (-439353773/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33165347/10000000000) (33165347/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497207511/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4995901097/5000000000) := sin_encl2 _ (3307/2048) (iadd (2497207511/2500000000) (4995901097/5000000000) (imul_nn (9990288593/10000000000) (1998068729/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1458549/10000000000) (1458549/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-707013/31250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-38477729/2000000000) := imul_px (-707013/31250000) (-38477729/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1182786953/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (956818549/2000000000) := imul_nn (1182786953/2500000000) (956818549/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (16094652537/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8107260491/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2997993081/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1892694973/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1961369/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1969767/1048576) := imul_nn (1961369/1048576) (1969767/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3839/2048) (4199/1048576) (by norm_num) hx5
  have hc5 : (-94652753/312500000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2952440091/10000000000) := cos_encl2 _ (3839/2048) (isub (-94652753/312500000) (-2952440091/10000000000) (imul_py (-747669021/2500000000) (-2990652103/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9553003/2500000000) (9553003/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2382566659/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9554295343/10000000000) := sin_encl2 _ (3839/2048) (iadd (2382566659/2500000000) (9554295343/10000000000) (imul_nn (4771121367/5000000000) (1908463849/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5988049/5000000000) (5988049/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1288117691/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-309979121/2500000000) := imul_px (-1288117691/10000000000) (-309979121/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (1000590557/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4063225997/10000000000) := imul_nn (1000590557/2500000000) (4063225997/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7403267423/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7487302249/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18992327633/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19204785781/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (545917/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (548227/262144) := imul_nn (545917/262144) (548227/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2137/1024) (1155/262144) (by norm_num) hx6
  have hc6 : (-1243348397/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4896704479/10000000000) := cos_encl2 _ (2137/1024) (isub (-1243348397/2500000000) (-4896704479/10000000000) (imul_py (-987014597/2000000000) (-2467512541/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38320603/10000000000) (38320603/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8675588319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (217979009/250000000) := sin_encl2 _ (2137/1024) (iadd (8675588319/10000000000) (217979009/250000000) (imul_nn (8697332129/10000000000) (173948331/200000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2174381/1000000000) (2174381/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1919818449/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1863938361/10000000000) := imul_px (-1919818449/10000000000) (-1863938361/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (660475303/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (673150219/2000000000) := imul_nn (660475303/2000000000) (673150219/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (12886716397/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13110666137/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5573676037/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5642634219/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1185919/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1190785/524288) := imul_nn (1185919/524288) (1190785/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2321/1024) (2433/524288) (by norm_num) hx7
  have hc7 : (-3222827581/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6374349741/10000000000) := cos_encl2 _ (2321/1024) (isub (-3222827581/5000000000) (-6374349741/10000000000) (imul_py (-3205018481/5000000000) (-6409967941/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-178091/50000000) (178091/50000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3822774493/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3852562101/5000000000) := sin_encl2 _ (2321/1024) (iadd (3822774493/5000000000) (3852562101/5000000000) (imul_nn (7675295271/10000000000) (7675377917/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5949257/2000000000) (5949257/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2292497583/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-558232371/2500000000) := imul_px (-2292497583/10000000000) (-558232371/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2678229537/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (54808947/200000000) := imul_nn (2678229537/10000000000) (54808947/200000000) hp7 hs7 (by norm_num)
  have hS7 : (5297109407/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10877736653/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4994586737/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12655492113/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (316847/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (318161/131072) := imul_nn (316847/131072) (318161/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4961/2048) (657/131072) (by norm_num) hx8
  have hc8 : (-7556159147/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7490019261/10000000000) := cos_encl2 _ (4961/2048) (isub (-7556159147/10000000000) (-7490019261/10000000000) (imul_py (-376156823/500000000) (-1880760487/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-33022687/10000000000) (33022687/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6550258561/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3312880477/5000000000) := sin_encl2 _ (4961/2048) (iadd (6550258561/10000000000) (3312880477/5000000000) (imul_nn (52703747/80000000) (329402557/500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-18854907/5000000000) (18854907/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1251712969/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2441522873/10000000000) := imul_px (-1251712969/5000000000) (-2441522873/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (427037783/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2195176347/10000000000) := imul_nn (427037783/2000000000) (2195176347/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2022698219/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (421810689/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (135540613/50000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27506160573/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2678349/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2689459/1048576) := imul_nn (2678349/1048576) (2689459/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2621/1024) (5555/1048576) (by norm_num) hx9
  have hc9 : (-1676529699/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-416214363/500000000) := cos_encl2 _ (2621/1024) (isub (-1676529699/2000000000) (-416214363/500000000) (imul_py (-8353526489/10000000000) (-4176704633/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-14561003/5000000000) (14561003/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2726406493/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5541398429/10000000000) := sin_encl2 _ (2621/1024) (iadd (2726406493/5000000000) (5541398429/10000000000) (imul_nn (5497067137/10000000000) (2748572139/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44254151/10000000000) (44254151/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-130439791/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1273270099/5000000000) := imul_px (-130439791/500000000) (-1273270099/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (834053837/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (344911923/2000000000) := imul_nn (834053837/5000000000) (344911923/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (21414051/39062500) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2944836791/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14388115137/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7307680047/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2806733/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2818099/1048576) := imul_nn (2806733/1048576) (2818099/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5493/2048) (5683/1048576) (by norm_num) hx10
  have hc10 : (-8986939119/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4469368993/5000000000) := cos_encl2 _ (5493/2048) (isub (-8986939119/10000000000) (-4469368993/5000000000) (imul_py (-8962904371/10000000000) (-4481386367/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6008687/2500000000) (6008687/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4386033663/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4483251859/10000000000) := sin_encl2 _ (5493/2048) (iadd (4386033663/10000000000) (4483251859/10000000000) (imul_nn (886922039/2000000000) (4434675327/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12144133/2500000000) (12144133/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1322306049/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-645882503/2500000000) := imul_px (-1322306049/5000000000) (-645882503/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1267678907/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (659649629/5000000000) := imul_nn (1267678907/10000000000) (659649629/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1418692479/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (330614357/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30043909181/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15275009723/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (730633/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (733687/262144) := imul_nn (730633/262144) (733687/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (715/256) (1527/262144) (by norm_num) hx11
  have hc11 : (-1883667093/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-234459469/250000000) := cos_encl2 _ (715/256) (isub (-1883667093/2000000000) (-234459469/250000000) (imul_py (-4699218419/5000000000) (-9398277387/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-19898627/10000000000) (19898627/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (13129859/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (694158891/2000000000) := sin_encl2 _ (715/256) (iadd (13129859/39062500) (694158891/2000000000) (imul_nn (3415990201/10000000000) (1708024079/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54746297/10000000000) (54746297/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2634720303/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-102993967/400000000) := imul_px (-2634720303/10000000000) (-102993967/400000000) hp11 hc11 (by norm_num)
  have hi11 : (57677187/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (970932991/10000000000) := imul_nn (57677187/625000000) (970932991/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (40532931/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (146258879/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30966744173/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31520952437/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3029025/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3041247/1048576) := imul_nn (3029025/1048576) (3041247/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (741/256) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4855302523/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9681935441/10000000000) := cos_encl2 _ (741/256) (isub (-4855302523/5000000000) (-9681935441/10000000000) (imul_py (-9696352577/10000000000) (-969618791/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-14252469/10000000000) (14252469/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2389005583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (156379121/625000000) := sin_encl2 _ (741/256) (iadd (2389005583/10000000000) (156379121/625000000) (imul_nn (2445514993/10000000000) (1222778263/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-5650941/1000000000) (5650941/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-25937701/100000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2536388587/10000000000) := imul_px (-25937701/100000000) (-2536388587/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (625850743/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (334159601/5000000000) := imul_nn (625850743/10000000000) (334159601/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-478221089/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-112818387/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7898148729/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32189271639/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3126595/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3139261/1048576) := imul_nn (3126595/1048576) (3139261/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6119/2048) (6333/1048576) (by norm_num) hx13
  have hc13 : (-9891213577/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1974505733/2000000000) := cos_encl2 _ (6119/2048) (isub (-9891213577/10000000000) (-1974505733/2000000000) (imul_py (-4940980619/5000000000) (-2470445251/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-9252339/10000000000) (9252339/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (368057351/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (795811959/5000000000) := sin_encl2 _ (6119/2048) (iadd (368057351/2500000000) (795811959/5000000000) (imul_nn (153191269/1000000000) (191492579/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29841643/5000000000) (29841643/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2532021977/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-123854859/500000000) := imul_px (-2532021977/10000000000) (-123854859/500000000) hp13 hc13 (by norm_num)
  have hi13 : (46174281/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (203717507/5000000000) := imul_nn (46174281/1250000000) (203717507/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2461563711/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1070547843/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7990497291/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (32596706653/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1608465/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1615087/524288) := imul_nn (1608465/524288) (1615087/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (787/256) (3311/524288) (by norm_num) hx14
  have hc14 : (-998156397/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-997286181/1000000000) := cos_encl2 _ (787/256) (isub (-998156397/1000000000) (-997286181/1000000000) (imul_py (-997731237/1000000000) (-997711341/1000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10629/25000000) (10629/25000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (610206979/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (736238477/10000000000) := sin_encl2 _ (787/256) (iadd (610206979/10000000000) (736238477/10000000000) (imul_nn (134643203/2000000000) (673229441/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-15752259/2500000000) (15752259/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2456508789/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-120213969/500000000) := imul_px (-2456508789/10000000000) (-120213969/500000000) hp14 hc14 (by norm_num)
  have hi14 : (29422007/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (7247667/400000000) := imul_nn (29422007/2000000000) (7247667/400000000) hp14 hs14 (by norm_num)
  have hS14 : (-7379636211/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-208952211/312500000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (32109099199/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (4097237291/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1650349/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1657171/524288) := imul_nn (1650349/524288) (1657171/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1615/512) (3411/524288) (by norm_num) hx15
  have hc15 : (-625001221/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499538723/2500000000) := cos_encl2 _ (1615/512) (isub (-625001221/625000000) (-2499538723/2500000000) (imul_py (-399967721/400000000) (-9998981403/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-826511/10000000000) (826511/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-192093209/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-12396339/2000000000) := sin_encl2 _ (1615/512) (iadd (-192093209/10000000000) (-12396339/2000000000) (imul_py (-127038797/10000000000) (-127036107/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-16263603/2500000000) (16263603/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1186240249/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2322378133/10000000000) := imul_px (-1186240249/5000000000) (-2322378133/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-45573651/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-14397149/10000000000) := imul_px (-45573651/10000000000) (-14397149/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-9752116709/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1801769777/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (8015881387/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32763501179/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1689703/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1696665/524288) := imul_nn (1689703/524288) (1696665/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3307/1024) (3481/524288) (by norm_num) hx16
  have hc16 : (-2491805447/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4977672551/5000000000) := cos_encl2 _ (3307/1024) (isub (-2491805447/2500000000) (-4977672551/5000000000) (imul_py (-9961393227/10000000000) (-9961173663/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-5828561/10000000000) (5828561/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-944002353/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-12682907/156250000) := sin_encl2 _ (3307/1024) (iadd (-944002353/10000000000) (-12682907/156250000) (imul_py (-219465969/2500000000) (-35113781/400000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-66138477/10000000000) (66138477/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2284997021/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2233366907/10000000000) := imul_px (-2284997021/10000000000) (-2233366907/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-108206811/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-91048447/5000000000) := imul_px (-108206811/5000000000) (-91048447/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1203711373/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-702638487/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15923555963/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (6516280857/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (107925/32768) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (108363/32768) := imul_nn (107925/32768) (108363/32768) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6759/2048) (219/32768) (by norm_num) hx17
  have hc17 : (-9884897161/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1232944071/1250000000) := cos_encl2 _ (6759/2048) (isub (-9884897161/10000000000) (-1232944071/1250000000) (imul_py (-987433513/1000000000) (-9874114599/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-10562031/10000000000) (10562031/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-329268703/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1514320951/10000000000) := sin_encl2 _ (6759/2048) (iadd (-329268703/2000000000) (-1514320951/10000000000) (imul_py (-1580349881/10000000000) (-316062917/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-32996817/5000000000) (32996817/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2194302259/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-107081427/500000000) := imul_px (-2194302259/10000000000) (-107081427/500000000) hp17 hc17 (by norm_num)
  have hi17 : (-182732063/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-41099707/1250000000) := imul_px (-182732063/5000000000) (-41099707/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (-14231415989/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-3345961083/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (157408239/50000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (32252606629/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3522997/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3537483/1048576) := imul_nn (3522997/1048576) (3537483/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6895/2048) (7243/1048576) (by norm_num) hx18
  have hc18 : (-9763121427/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9732052549/10000000000) := cos_encl2 _ (6895/2048) (isub (-9763121427/10000000000) (-9732052549/10000000000) (imul_py (-4873851631/5000000000) (-4873735357/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-3083633/2000000000) (3083633/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2299434301/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2164717247/10000000000) := sin_encl2 _ (6895/2048) (iadd (-2299434301/10000000000) (-2164717247/10000000000) (imul_py (-174383/781250) (-558012287/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-67331901/10000000000) (67331901/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-105122447/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2048961367/10000000000) := imul_px (-105122447/500000000) (-2048961367/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-495173931/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-455754013/10000000000) := imul_px (-495173931/10000000000) (-455754013/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-16333864929/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-15432805699/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (30986473869/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3974606577/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3588921/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3603655/1048576) := imul_nn (3588921/1048576) (3603655/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (439/128) (7367/1048576) (by norm_num) hx19
  have hc19 : (-2401957773/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-74747427/78125000) := cos_encl2 _ (439/128) (isub (-2401957773/2500000000) (-74747427/78125000) (imul_py (-9587869191/10000000000) (-9587632557/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-19961901/10000000000) (19961901/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-363577841/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2773829259/10000000000) := sin_encl2 _ (439/128) (iadd (-363577841/1250000000) (-2773829259/10000000000) (imul_py (-2774669/9765625) (-2841190931/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-8420209/1250000000) (8420209/1250000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-125651541/625000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-489122687/2500000000) := imul_px (-125651541/625000000) (-489122687/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-152156267/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-5672197/100000000) := imul_px (-152156267/2500000000) (-5672197/100000000) hp19 hs19 (by norm_num)
  have hS19 : (-3668857917/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-17389296447/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (30377848801/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (7807408229/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (1825853/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1833411/524288) := imul_nn (1825853/524288) (1833411/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7147/2048) (3779/524288) (by norm_num) hx20
  have hc20 : (-9424633483/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9375208179/10000000000) := cos_encl2 _ (7147/2048) (isub (-9424633483/10000000000) (-9375208179/10000000000) (imul_py (-9400042923/10000000000) (-9399798739/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-153691/62500000) (153691/62500000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-869845113/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-835945811/2500000000) := sin_encl2 _ (7147/2048) (iadd (-869845113/2500000000) (-835945811/2500000000) (imul_py (-42645327/125000000) (-26652637/78125000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-16938573/2500000000) (16938573/2500000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-479769433/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-932425569/5000000000) := imul_px (-479769433/2500000000) (-932425569/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-708483949/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-332561041/5000000000) := imul_px (-708483949/10000000000) (-332561041/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-20263367317/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-3850829517/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (7417341213/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (15282255417/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3711167/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3726145/1048576) := imul_nn (3711167/1048576) (3726145/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7263/2048) (7489/1048576) (by norm_num) hx21
  have hc21 : (-2304990691/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9163473199/10000000000) := cos_encl2 _ (7263/2048) (isub (-2304990691/2500000000) (-9163473199/10000000000) (imul_py (-9191835199/10000000000) (-2297900191/2500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-5625513/2000000000) (5625513/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-250246467/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-193627281/500000000) := sin_encl2 _ (7263/2048) (iadd (-250246467/625000000) (-193627281/500000000) (imul_py (-3938294769/10000000000) (-3938194323/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-65648703/10000000000) (65648703/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1829365551/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1775419327/10000000000) := imul_px (-1829365551/10000000000) (-1775419327/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-397218321/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-75030419/1000000000) := imul_px (-397218321/5000000000) (-75030419/1000000000) hp21 hs21 (by norm_num)
  have hS21 : (-5523183217/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-328586983/156250000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (2887492821/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (7453551661/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (1883943/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1891545/524288) := imul_nn (1883943/524288) (1891545/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3687/1024) (3801/524288) (by norm_num) hx22
  have hc22 : (-8997109809/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8932634051/10000000000) := cos_encl2 _ (3687/1024) (isub (-8997109809/10000000000) (-8932634051/10000000000) (imul_py (-8964989731/10000000000) (-8964754129/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-16060039/5000000000) (16060039/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1123863197/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1091336753/2500000000) := sin_encl2 _ (3687/1024) (iadd (-1123863197/2500000000) (-1091336753/2500000000) (imul_py (-4430458117/10000000000) (-4430341683/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-64994671/10000000000) (64994671/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1741571243/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-210979117/1250000000) := imul_px (-1741571243/10000000000) (-210979117/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-174037029/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-824838051/10000000000) := imul_px (-174037029/2000000000) (-824838051/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-23834304111/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-2839674981/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (5600948613/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (28989368593/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (955509/262144) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (959371/262144) := imul_nn (955509/262144) (959371/262144) hT hL23 (by norm_num)
  have hd23 := dtrig _ (935/256) (1931/262144) (by norm_num) hx23
  have hc23 : (-2189946057/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-108594137/125000000) := cos_encl2 _ (935/256) (isub (-2189946057/2500000000) (-108594137/125000000) (imul_py (-4361887967/5000000000) (-4361769627/5000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-18004147/5000000000) (18004147/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-309536697/625000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4823932713/10000000000) := sin_encl2 _ (935/256) (iadd (-309536697/625000000) (-4823932713/10000000000) (imul_py (-1222081561/2500000000) (-4888193621/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-16065227/2500000000) (16065227/2500000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1656059303/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-200331693/1250000000) := imul_px (-1656059303/10000000000) (-200331693/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-936299093/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-444953399/5000000000) := imul_px (-936299093/10000000000) (-444953399/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-12745181707/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-1520003337/625000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (6767110993/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (5619892359/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3873951/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3890017/1048576) := imul_nn (3873951/1048576) (3890017/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3791/1024) (8033/1048576) (by norm_num) hx24
  have hc24 : (-1702065417/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-263394359/312500000) := cos_encl2 _ (3791/1024) (isub (-1702065417/2000000000) (-263394359/312500000) (imul_py (-1693919511/2000000000) (-4234674509/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-4072953/1000000000) (4072953/1000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2690727259/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5251529603/10000000000) := sin_encl2 _ (3791/1024) (iadd (-2690727259/5000000000) (-5251529603/10000000000) (imul_py (-5316570067/10000000000) (-2658207027/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-64884451/10000000000) (64884451/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-786464927/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1519623301/10000000000) := imul_px (-786464927/5000000000) (-1519623301/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-497316401/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-473407701/5000000000) := imul_px (-497316401/5000000000) (-473407701/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-6765823317/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-25839676693/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (2607381117/1000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (27152646393/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (3923711/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3939585/1048576) := imul_nn (3923711/1048576) (3939585/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7679/2048) (7937/1048576) (by norm_num) hx25
  have hc25 : (-1650323271/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-408245767/500000000) := cos_encl2 _ (7679/2048) (isub (-1650323271/2000000000) (-408245767/500000000) (imul_py (-4104191711/5000000000) (-8208148273/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-43232933/10000000000) (43232933/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-5773737693/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-2824655211/5000000000) := sin_encl2 _ (7679/2048) (iadd (-5773737693/10000000000) (-2824655211/5000000000) (imul_py (-5711605869/10000000000) (-2855721123/5000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-3883239/625000000) (3883239/625000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1492395063/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-72001951/500000000) := imul_px (-1492395063/10000000000) (-72001951/500000000) hp25 hc25 (by norm_num)
  have hi25 : (-130530451/1250000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-996363967/10000000000) := imul_px (-130530451/1250000000) (-996363967/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-28555688331/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-27279715713/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (12514783781/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (13078141213/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2971773/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (62055/16384) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (62313/16384) := imul_nn (62055/16384) (62313/16384) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7773/2048) (129/16384) (by norm_num) hx26
  have hc26 : (-319422621/400000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7889542489/10000000000) := cos_encl2 _ (7773/2048) (isub (-319422621/400000000) (-7889542489/10000000000) (imul_py (-7937677027/10000000000) (-7937430987/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-23944249/5000000000) (23944249/5000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-3072353993/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6019524299/10000000000) := sin_encl2 _ (7773/2048) (iadd (-3072353993/5000000000) (-6019524299/10000000000) (imul_py (-3041105203/5000000000) (-6082021879/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-3124879/500000000) (3124879/500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1414494993/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-681180827/5000000000) := imul_px (-1414494993/10000000000) (-681180827/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1088421183/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-103944799/1000000000) := imul_px (-1088421183/10000000000) (-103944799/1000000000) hp26 hs26 (by norm_num)
  have hS26 : (-7492545831/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-28642077367/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (23941146379/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (6279208609/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (182049/1048576) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (1004381/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1008547/262144) := imul_nn (1004381/262144) (1008547/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7863/2048) (2083/262144) (by norm_num) hx27
  have hc27 : (-7713868601/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-761151961/1000000000) := cos_encl2 _ (7863/2048) (isub (-7713868601/10000000000) (-761151961/1000000000) (imul_py (-3831407531/5000000000) (-7662573149/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-51053539/10000000000) (51053539/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-6485938671/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1272791631/2000000000) := sin_encl2 _ (7863/2048) (iadd (-6485938671/10000000000) (-1272791631/2000000000) (imul_py (-803131229/1250000000) (-3212423497/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-60888839/10000000000) (60888839/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-334811703/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-643941603/5000000000) := imul_px (-334811703/2500000000) (-643941603/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (-563029599/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-538396749/5000000000) := imul_px (-563029599/5000000000) (-538396749/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (-3913678767/1250000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-29929960573/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (22815087181/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (12020020469/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (357131/2097152) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (4061541/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4078235/1048576) := imul_nn (4061541/1048576) (4078235/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7949/2048) (8347/1048576) (by norm_num) hx28
  have hc28 : (-7439998423/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-366622113/500000000) := cos_encl2 _ (7949/2048) (isub (-7439998423/10000000000) (-366622113/500000000) (imul_py (-3693168677/5000000000) (-7386103329/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-53661069/10000000000) (53661069/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1699966823/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6682058499/10000000000) := sin_encl2 _ (7949/2048) (iadd (-1699966823/2500000000) (-6682058499/10000000000) (imul_py (-3370534843/5000000000) (-1348171221/2000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-29398803/5000000000) (29398803/5000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-316745529/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1216577107/10000000000) := imul_px (-316745529/2500000000) (-1216577107/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-1157972053/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-6929171/62500000) := imul_px (-1157972053/10000000000) (-6929171/62500000) hp28 hs28 (by norm_num)
  have hS28 : (-8144103063/2500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-389331721/125000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2707139391/1250000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (11465686789/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (350535/2097152) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (4104609/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4121183/1048576) := imul_nn (4104609/1048576) (4121183/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8033/2048) (8287/1048576) (by norm_num) hx29
  have hc29 : (-3579668877/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7047867607/10000000000) := cos_encl2 _ (8033/2048) (isub (-3579668877/5000000000) (-7047867607/10000000000) (imul_py (-1775928401/2500000000) (-7103491757/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-1112483/200000000) (1112483/200000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7094411953/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1745477361/2500000000) := sin_encl2 _ (8033/2048) (iadd (-7094411953/10000000000) (-1745477361/2500000000) (imul_py (-35191353/50000000) (-7038050797/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-56141353/10000000000) (56141353/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-598334899/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-286862309/2500000000) := imul_px (-598334899/5000000000) (-286862309/2500000000) hp29 hc29 (by norm_num)
  have hi29 : (-1185817573/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-3552221/31250000) := imul_px (-1185817573/10000000000) (-3552221/31250000) hp29 hs29 (by norm_num)
  have hS29 : (-675461641/200000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-8073496729/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4094259511/2000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (10897331429/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (167625/1048576) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1377113/8388608) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (1036489/262144) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (1040695/262144) := imul_nn (1036489/262144) (1040695/262144) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4057/1024) (2103/262144) (by norm_num) hx30
  have hc30 : (-3439267057/5000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-422560621/625000000) := cos_encl2 _ (4057/1024) (isub (-3439267057/5000000000) (-422560621/625000000) (imul_py (-6819861753/10000000000) (-6819642297/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-58672361/10000000000) (58672361/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3684180837/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7258704261/10000000000) := sin_encl2 _ (4057/1024) (iadd (-3684180837/5000000000) (-7258704261/10000000000) (imul_py (-91420633/125000000) (-1462683059/2000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-27355517/5000000000) (27355517/5000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1129212231/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-16887599/156250000) := imul_px (-1129212231/10000000000) (-16887599/156250000) hp30 hc30 (by norm_num)
  have hi30 : (-1209624607/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-46414959/400000000) := imul_px (-1209624607/10000000000) (-46414959/400000000) hp30 hs30 (by norm_num)
  have hS30 : (-34902294281/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-8343698313/2500000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (4815418237/2500000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (20634288883/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1317505/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (338333/2097152) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4185803/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4202805/1048576) := imul_nn (4185803/1048576) (4202805/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4) (8501/1048576) (by norm_num) hx31
  have hc31 : (-6597791591/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6474866017/10000000000) := cos_encl2 _ (4) (isub (-6597791591/10000000000) (-6474866017/10000000000) (imul_py (-6536436209/10000000000) (-6536221399/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-30677691/5000000000) (30677691/5000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-3810508527/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7514784143/10000000000) := sin_encl2 _ (4) (iadd (-3810508527/5000000000) (-7514784143/10000000000) (imul_py (-3784012477/5000000000) (-7567776243/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-529921/100000000) (529921/100000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-266105011/2500000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1016934913/10000000000) := imul_px (-266105011/2500000000) (-1016934913/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-307374187/2500000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-590131621/5000000000) := imul_px (-307374187/2500000000) (-590131621/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-1438668573/400000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-6878345633/2000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (90160881/50000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (19454025641/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2590297/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2661395/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (2112313/524288) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (2120903/524288) := imul_nn (2112313/524288) (2120903/524288) hT hL32 (by norm_num)
  have hd32 := dtrig _ (2067/512) (4295/524288) (by norm_num) hx32
  have hc32 : (-6315097507/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3093502189/5000000000) := cos_encl2 _ (2067/512) (isub (-6315097507/10000000000) (-3093502189/5000000000) (imul_py (-3125577911/5000000000) (-6250946063/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-12788337/2000000000) (12788337/2000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-7856531819/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-484615637/625000000) := sin_encl2 _ (2067/512) (iadd (-7856531819/10000000000) (-484615637/625000000) (imul_py (-195133049/250000000) (-7805060051/10000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-51209859/10000000000) (51209859/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1001773413/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-955234699/10000000000) := imul_px (-1001773413/10000000000) (-955234699/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-77893341/625000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-74821617/625000000) := imul_px (-77893341/625000000) (-74821617/625000000) hp32 hs32 (by norm_num)
  have hS32 : (-18484243869/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-2209185179/625000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (2098235343/1250000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (18256879769/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (636921/4194304) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1309121/8388608) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (4261861/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4279323/1048576) := imul_nn (4261861/1048576) (4279323/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8341/2048) (8731/1048576) (by norm_num) hx33
  have hc33 : (-1508957963/2500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5902015151/10000000000) := cos_encl2 _ (8341/2048) (isub (-1508957963/2500000000) (-5902015151/10000000000) (imul_py (-2984513481/5000000000) (-5968820041/10000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-6680489/1000000000) (6680489/1000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-8072837651/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-7973156953/10000000000) := sin_encl2 _ (8341/2048) (iadd (-8072837651/10000000000) (-7973156953/10000000000) (imul_py (-4011568183/5000000000) (-4011429119/5000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-9940257/2000000000) (9940257/2000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-941948203/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-896243427/10000000000) := imul_px (-941948203/10000000000) (-896243427/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-629921037/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1210754179/10000000000) := imul_px (-629921037/5000000000) (-1210754179/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-37910435941/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-36243206291/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (1552604067/1000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (1704612559/1000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2507013/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (1288523/8388608) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (1074507/262144) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (1078965/262144) := imul_nn (1074507/262144) (1078965/262144) hT hL34 (by norm_num)
  have hd34 := dtrig _ (2103/512) (2229/262144) (by norm_num) hx34
  have hc34 : (-2878644409/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-175537687/312500000) := cos_encl2 _ (2103/512) (isub (-2878644409/5000000000) (-175537687/312500000) (imul_py (-5687350201/10000000000) (-5687144601/10000000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-69938617/10000000000) (69938617/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8273567377/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8176551407/10000000000) := sin_encl2 _ (2103/512) (iadd (-8273567377/10000000000) (-8176551407/10000000000) (imul_py (-32129719/39062500) (-12851423/15625000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-48359313/10000000000) (48359313/10000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-442171041/5000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-839376951/10000000000) := imul_px (-442171041/5000000000) (-839376951/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1270852311/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-305454741/2500000000) := imul_px (-1270852311/10000000000) (-305454741/2500000000) hp34 hs34 (by norm_num)
  have hS34 : (-38794778023/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-18541291621/5000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (14255188359/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (7912153313/5000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2468143/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (39651/262144) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (4333861/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4351707/1048576) := imul_nn (4333861/1048576) (4351707/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4241/1024) (8923/1048576) (by norm_num) hx35
  have hc35 : (-273727731/500000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-266557297/500000000) := cos_encl2 _ (4241/1024) (isub (-273727731/500000000) (-266557297/500000000) (imul_py (-5402948093/10000000000) (-5402752467/10000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-71606527/10000000000) (71606527/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1692147021/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8368476187/10000000000) := sin_encl2 _ (4241/1024) (iadd (-1692147021/2000000000) (-8368476187/10000000000) (imul_py (-8414757983/10000000000) (-8414453309/10000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-22988561/5000000000) (22988561/5000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-828062307/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-156855947/2000000000) := imul_px (-828062307/10000000000) (-156855947/2000000000) hp35 hc35 (by norm_num)
  have hi35 : (-639870849/5000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-307777463/2500000000) := imul_px (-639870849/5000000000) (-307777463/2500000000) hp35 hs35 (by norm_num)
  have hS35 : (-3962284033/1000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-37866862977/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (12975446661/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (7296598387/5000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2430945/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2499969/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (546025/131072) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (548247/131072) := imul_nn (546025/131072) (548247/131072) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8549/2048) (1111/131072) (by norm_num) hx36
  have hc36 : (-1039520827/2000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2525924559/5000000000) := cos_encl2 _ (8549/2048) (isub (-1039520827/2000000000) (-2525924559/5000000000) (imul_py (-2562409339/5000000000) (-204985383/400000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-72785457/10000000000) (72785457/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-2157604937/2500000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2135808177/2500000000) := sin_encl2 _ (8549/2048) (iadd (-2157604937/2500000000) (-2135808177/2500000000) (imul_py (-4293490233/5000000000) (-858667199/1000000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-21719641/5000000000) (21719641/5000000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-774493767/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-29279631/400000000) := imul_px (-774493767/10000000000) (-29279631/400000000) hp36 hc36 (by norm_num)
  have hi36 : (-321504203/2500000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1237876941/10000000000) := imul_px (-321504203/2500000000) (-1237876941/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-40397334097/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-4824856719/1250000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (11689429849/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (13355319833/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (299413/2097152) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (615961/4194304) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (1100347/262144) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (1104837/262144) := imul_nn (1100347/262144) (1104837/262144) hT hL37 (by norm_num)
  have hd37 := dtrig _ (4307/1024) (2245/262144) (by norm_num) hx37
  have hc37 : (-984928407/2000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-2387337543/5000000000) := cos_encl2 _ (4307/1024) (isub (-984928407/2000000000) (-2387337543/5000000000) (imul_py (-1212436871/2500000000) (-4849569637/10000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-74894551/10000000000) (74894551/10000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8786814763/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-8703427633/10000000000) := sin_encl2 _ (4307/1024) (iadd (-8786814763/10000000000) (-8703427633/10000000000) (imul_py (-2186320387/2500000000) (-546560053/625000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-8306643/2000000000) (8306643/2000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-361607961/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-681686301/10000000000) := imul_px (-361607961/5000000000) (-681686301/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-129040127/1000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-124259919/1000000000) := imul_px (-129040127/1000000000) (-124259919/1000000000) hp37 hs37 (by norm_num)
  have hS37 : (-41120550019/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-39280540053/10000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (10399028579/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (12112720643/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (590279/4194304) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2429183/16777216) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (2217053/524288) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (2226083/524288) := imul_nn (2217053/524288) (2226083/524288) hT hL38 (by norm_num)
  have hd38 := dtrig _ (4339/1024) (4515/524288) (by norm_num) hx38
  have hc38 : (-4650713783/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-2248692369/5000000000) := cos_encl2 _ (4339/1024) (isub (-4650713783/10000000000) (-2248692369/5000000000) (imul_py (-4574134067/10000000000) (-2286982227/5000000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-19144929/2500000000) (19144929/2500000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-558245791/625000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-1770564193/2000000000) := sin_encl2 _ (4339/1024) (iadd (-558245791/625000000) (-1770564193/2000000000) (imul_py (-8892541681/10000000000) (-444610597/500000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-1575639/400000000) (1575639/400000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-84172449/1250000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-632932607/10000000000) := imul_px (-84172449/1250000000) (-632932607/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-646629899/5000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-622944153/5000000000) := imul_px (-646629899/5000000000) (-622944153/5000000000) hp38 hs38 (by norm_num)
  have hS38 : (-41793929611/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-1995673633/500000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (9105768781/10000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (10866832337/10000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2328285/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (598973/4194304) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (2232885/524288) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (2241995/524288) := imul_nn (2232885/524288) (2241995/524288) hT hL39 (by norm_num)
  have hd39 := dtrig _ (2185/512) (4555/524288) (by norm_num) hx39
  have hc39 : (-4381297131/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4224283449/10000000000) := cos_encl2 _ (2185/512) (isub (-4381297131/10000000000) (-4224283449/10000000000) (imul_py (-4302871487/10000000000) (-4302709093/10000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-19606411/2500000000) (19606411/2500000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-9064303913/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-280912399/312500000) := sin_encl2 _ (2185/512) (iadd (-9064303913/10000000000) (-280912399/312500000) (imul_py (-9026920681/10000000000) (-451329/500000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-584113/156250000) (584113/156250000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-156419199/2500000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-36639481/625000000) := imul_px (-156419199/2500000000) (-36639481/625000000) hp39 hc39 (by norm_num)
  have hi39 : (-323609907/2500000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1247490167/10000000000) := imul_px (-323609907/2500000000) (-1247490167/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-42419606407/10000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-10124926089/2500000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (7811329153/10000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (961934217/1000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (2296725/16777216) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2363883/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (1124109/262144) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (1128691/262144) := imul_nn (1124109/262144) (1128691/262144) hT hL40 (by norm_num)
  have hd40 := dtrig _ (275/64) (2291/262144) (by norm_num) hx40
  have hc40 : (-2058280249/5000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1978244963/5000000000) := cos_encl2 _ (275/64) (isub (-2058280249/5000000000) (-1978244963/5000000000) (imul_py (-403660229/1000000000) (-2018224067/5000000000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-1249347/156250000) (1249347/156250000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9184367451/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-9113462511/10000000000) := sin_encl2 _ (275/64) (iadd (-9184367451/10000000000) (-9113462511/10000000000) (imul_py (-114363621/125000000) (-4574370141/5000000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-35277771/10000000000) (35277771/10000000000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-116003363/2000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-270812789/5000000000) := imul_px (-116003363/2000000000) (-270812789/5000000000) hp40 hc40 (by norm_num)
  have hi40 : (-1294062739/10000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-311897951/2500000000) := imul_px (-1294062739/10000000000) (-311897951/2500000000) hp40 hs40 (by norm_num)
  have hS40 : (-21499811611/5000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-20520664967/5000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (3258633207/5000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (4185875183/5000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (566589/4194304) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (583269/4194304) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (4526631/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4544985/1048576) := imul_nn (4526631/1048576) (4544985/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (8859/2048) (9177/1048576) (by norm_num) hx41
  have hc41 : (-963111853/2500000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-3690190943/10000000000) := cos_encl2 _ (8859/2048) (isub (-963111853/2500000000) (-3690190943/10000000000) (imul_py (-942847849/2500000000) (-3771246959/10000000000) pt117.1 hd41.1 (by norm_num)) (imul_nx (-5066001/625000000) (5066001/625000000) pt117.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9294572843/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1153525587/1250000000) := sin_encl2 _ (8859/2048) (iadd (-9294572843/10000000000) (-1153525587/1250000000) (imul_py (-4630783059/5000000000) (-9261211421/10000000000) pt117.2 hd41.1 (by norm_num)) (imul_nx (-1320269/400000000) (1320269/400000000) pt117.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-535729683/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-249245357/5000000000) := imul_px (-535729683/10000000000) (-249245357/5000000000) hp41 hc41 (by norm_num)
  have hi41 : (-646261717/5000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-155824401/1250000000) := imul_px (-646261717/5000000000) (-155824401/1250000000) hp41 hs41 (by norm_num)
  have hS41 : (-8707070581/2000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-5192477581/1250000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (261237149/500000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (3562577579/5000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (1118553/8388608) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2303399/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (4556105/1048576) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (4574903/1048576) := imul_nn (4556105/1048576) (4574903/1048576) hT hL42 (by norm_num)
  have hd42 := dtrig _ (8917/2048) (9399/1048576) (by norm_num) hx42
  have hc42 : (-3591564497/10000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-1711771001/5000000000) := cos_encl2 _ (8917/2048) (isub (-3591564497/10000000000) (-1711771001/5000000000) (imul_py (-1753811853/5000000000) (-3507482793/10000000000) pt120.1 hd42.1 (by norm_num)) (imul_nx (-83940791/10000000000) (83940791/10000000000) pt120.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9396085881/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-2333206977/2500000000) := sin_encl2 _ (8917/2048) (iadd (-9396085881/10000000000) (-2333206977/2500000000) (imul_py (-4682322499/5000000000) (-9364268791/10000000000) pt120.2 hd42.1 (by norm_num)) (imul_nx (-31440883/10000000000) (31440883/10000000000) pt120.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-123274417/2500000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-57062703/1250000000) := imul_px (-123274417/2500000000) (-57062703/1250000000) hp42 hc42 (by norm_num)
  have hi42 : (-645009721/5000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-311114271/2500000000) := imul_px (-645009721/5000000000) (-311114271/2500000000) hp42 hs42 (by norm_num)
  have hS42 : (-44028450573/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-1312385071/312500000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (1967361769/5000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (2940349037/5000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have e1 := imul_nx (19357679797/10000000000) (20638336207/10000000000) hM hS42 (by norm_num)
  have e2 := imul_nn (285882257/625000000) (1715969321/2500000000) hT hI42 (by norm_num)
  have e3 := icmul (-2588762757/1250000000) (-1198316763/625000000) (((42:ℕ)):ℝ) (by positivity) hr42 (by norm_num)
  have hPR : (3221693853/10000000000) ≤ PRe 42 σ t ∧ PRe 42 σ t ≤ (8329145283/10000000000) := iadd (3221693853/10000000000) (8329145283/10000000000) (iadd (23931795909/10000000000) (27502213491/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-25694728577/5000000000) (-48820724641/10000000000) hT hS42 (by norm_num)
  have f2 := imul_py (-2756577223/10000000000) (-181366163/1000000000) hM hI42 (by norm_num)
  have f3 := icmul (-13545204141/2500000000) (-6533399691/1250000000) (((42:ℕ)):ℝ) (by positivity) hi42 (by norm_num)
  have hPI : (672850501/2500000000) ≤ PIm 42 σ t ∧ PIm 42 σ t ≤ (4058334573/5000000000) := isub (672850501/2500000000) (4058334573/5000000000) (isub (-12393948881/2500000000) (-23032073709/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3221693853/10000000000)^2 ≤ PRe 42 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (672850501/2500000000)^2 ≤ PIm 42 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 42 σ t (17/32) (69/128) (747/640) (2303399/16777216) (3221693853/10000000000) (672850501/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp42.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (747/640) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  refine ⟨43, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (747/640) ≤ t ∧ t ≤ (75/64) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (212025/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (212935/262144) := imul_nn (212025/262144) (212935/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (415/512) (455/262144) (by norm_num) hx2
  have hc2 : (6878434069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3451800129/5000000000) := cos_encl2 _ (415/512) (isub (6878434069/10000000000) (3451800129/5000000000) (imul_nn (6891011973/10000000000) (3445511177/5000000000) pt123.1 hd2.1 (by norm_num)) (imul_px (-786119/625000000) (786119/625000000) pt123.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3617334889/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1451720403/2000000000) := sin_encl2 _ (415/512) (iadd (3617334889/5000000000) (1451720403/2000000000) (imul_nn (3623315219/5000000000) (1449328271/2000000000) pt123.2 hd2.1 (by norm_num)) (imul_px (-598033/500000000) (598033/500000000) pt123.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4733860891/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (955396267/2000000000) := imul_nn (4733860891/10000000000) (955396267/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4979028653/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (313914163/625000000) := imul_nn (4979028653/10000000000) (313914163/625000000) hp2 hs2 (by norm_num)
  have hS2 : (14733860891/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2955396267/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4979028653/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (313914163/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1344169/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1349975/1048576) := imul_nn (1344169/1048576) (1349975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2631/2048) (2903/1048576) (by norm_num) hx3
  have hc3 : (2795830731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2848960733/10000000000) := cos_encl2 _ (2631/2048) (isub (2795830731/10000000000) (2848960733/10000000000) (imul_nn (2822390323/10000000000) (2822401141/10000000000) pt124.1 hd3.1 (by norm_num)) (imul_px (-3319949/1250000000) (3319949/1250000000) pt124.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2396396831/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9601251821/10000000000) := sin_encl2 _ (2631/2048) (iadd (2396396831/2500000000) (9601251821/10000000000) (imul_nn (9593401189/10000000000) (2398359489/2500000000) pt124.2 hd3.1 (by norm_num)) (imul_px (-1562773/2000000000) (1562773/2000000000) pt124.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1546366949/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (49666773/312500000) := imul_nn (1546366949/10000000000) (49666773/312500000) hp3 hc3 (by norm_num)
  have hi3 : (1060352851/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (267810329/500000000) := imul_nn (1060352851/2000000000) (267810329/500000000) hp3 hs3 (by norm_num)
  have hS3 : (3179732/1953125) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16366318071/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2570198227/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2594708297/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1696201/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1703479/1048576) := imul_nn (1696201/1048576) (1703479/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (415/256) (3639/1048576) (by norm_num) hx4
  have hc4 : (-268711253/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-468098837/10000000000) := cos_encl2 _ (415/256) (isub (-268711253/5000000000) (-468098837/10000000000) (imul_py (-251381093/5000000000) (-502759157/10000000000) pt125.1 hd4.1 (by norm_num)) (imul_px (-216627/62500000) (216627/62500000) pt125.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2496387143/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (998909831/1000000000) := sin_encl2 _ (415/256) (iadd (2496387143/2500000000) (998909831/1000000000) (imul_nn (9987293369/10000000000) (9987353513/10000000000) pt125.2 hd4.1 (by norm_num)) (imul_nx (-1744797/10000000000) (1744797/10000000000) pt125.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-257318857/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-22171213/1000000000) := imul_px (-257318857/10000000000) (-22171213/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4729593563/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4782798121/10000000000) := imul_nn (4729593563/10000000000) (4782798121/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16022908983/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16144605941/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15010386471/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15161631309/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (984883/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (988877/524288) := imul_nn (984883/524288) (988877/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3855/2048) (1997/524288) (by norm_num) hx5
  have hc5 : (-3101389781/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3028854837/10000000000) := cos_encl2 _ (3855/2048) (isub (-3101389781/10000000000) (-3028854837/10000000000) (imul_py (-3065133427/10000000000) (-3065111191/10000000000) pt126.1 hd5.1 (by norm_num)) (imul_px (-18128177/5000000000) (18128177/5000000000) pt126.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (190138391/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9530338637/10000000000) := sin_encl2 _ (3855/2048) (iadd (190138391/200000000) (9530338637/10000000000) (imul_nn (1189824321/1250000000) (9518663619/10000000000) pt126.2 hd5.1 (by norm_num)) (imul_nx (-5837509/5000000000) (5837509/5000000000) pt126.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-65947551/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1272007873/10000000000) := imul_px (-65947551/500000000) (-1272007873/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3992557309/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4053037751/10000000000) := imul_nn (3992557309/10000000000) (4053037751/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14703957963/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3718149517/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (950147189/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (960733453/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2192907/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2202101/1048576) := imul_nn (2192907/1048576) (2202101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1073/512) (4597/1048576) (by norm_num) hx6
  have hc6 : (-5049261731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-994667433/2000000000) := cos_encl2 _ (1073/512) (isub (-5049261731/10000000000) (-994667433/2000000000) (imul_py (-626415441/1250000000) (-626409421/1250000000) pt127.1 hd6.1 (by norm_num)) (imul_px (-37938203/10000000000) (37938203/10000000000) pt127.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8631653509/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4337838183/5000000000) := sin_encl2 _ (1073/512) (iadd (8631653509/10000000000) (4337838183/5000000000) (imul_nn (2163405839/2500000000) (8653706519/10000000000) pt127.2 hd6.1 (by norm_num)) (imul_nx (-21969847/10000000000) (21969847/10000000000) pt127.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-974552451/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-378621743/2000000000) := imul_px (-974552451/5000000000) (-378621743/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (164282633/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3348965499/10000000000) := imul_nn (164282633/500000000) (3348965499/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12754853061/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12979489353/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (557214911/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22563634559/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2381569/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2391295/1048576) := imul_nn (2381569/1048576) (2391295/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4661/2048) (4863/1048576) (by norm_num) hx7
  have hc7 : (-1629071531/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6445578593/10000000000) := cos_encl2 _ (4661/2048) (isub (-1629071531/2500000000) (-6445578593/10000000000) (imul_py (-810120901/1250000000) (-6480897509/10000000000) pt128.1 hd7.1 (by norm_num)) (imul_px (-8829729/2500000000) (8829729/2500000000) pt128.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1896360387/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7645637249/10000000000) := sin_encl2 _ (4661/2048) (iadd (1896360387/2500000000) (7645637249/10000000000) (imul_nn (475968653/625000000) (7615580349/10000000000) pt128.2 hd7.1 (by norm_num)) (imul_nx (-300569/100000000) (300569/100000000) pt128.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2317618583/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-564470223/2500000000) := imul_px (-2317618583/10000000000) (-564470223/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (53143479/200000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2719289889/10000000000) := imul_nn (53143479/200000000) (2719289889/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5218617239/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10721608461/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2494577039/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (790091389/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (636249/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (638887/262144) := imul_nn (636249/262144) (638887/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4981/2048) (1319/262144) (by norm_num) hx8
  have hc8 : (-3809945127/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1888559999/2500000000) := cos_encl2 _ (4981/2048) (isub (-3809945127/5000000000) (-1888559999/2500000000) (imul_py (-3793556573/5000000000) (-474188569/625000000) pt129.1 hd8.1 (by norm_num)) (imul_px (-8194277/2500000000) (8194277/2500000000) pt129.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3238006183/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (102381957/156250000) := sin_encl2 _ (4981/2048) (iadd (3238006183/5000000000) (102381957/156250000) (imul_nn (814273447/1250000000) (3257135019/5000000000) pt129.2 hd8.1 (by norm_num)) (imul_nx (-3817521/1000000000) (3817521/1000000000) pt129.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-315567581/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2462456917/10000000000) := imul_px (-315567581/1250000000) (-2462456917/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (211098687/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (217088617/1000000000) := imul_nn (211098687/1000000000) (217088617/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (791269383/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1032393943/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1352837863/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13726905309/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2689149/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2700163/1048576) := imul_nn (2689149/1048576) (2700163/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5263/2048) (5507/1048576) (by norm_num) hx9
  have hc9 : (-8437872551/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4190459287/5000000000) := cos_encl2 _ (5263/2048) (isub (-8437872551/10000000000) (-4190459287/5000000000) (imul_py (-8409453551/10000000000) (-4204668787/5000000000) pt130.1 hd9.1 (by norm_num)) (imul_px (-28419/10000000) (28419/10000000) pt130.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1073392081/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5455365991/10000000000) := sin_encl2 _ (5263/2048) (iadd (1073392081/2000000000) (5455365991/10000000000) (imul_nn (1352781471/2500000000) (10568751/19531250) pt130.2 hd9.1 (by norm_num)) (imul_nx (-44165479/10000000000) (44165479/10000000000) pt130.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-656495577/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1281932337/5000000000) := imul_px (-656495577/2500000000) (-1281932337/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (820921959/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (848892567/5000000000) := imul_nn (820921959/5000000000) (848892567/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (2643355761/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (569528687/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14349300589/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3643949469/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2817943/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2829417/1048576) := imul_nn (2817943/1048576) (2829417/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5515/2048) (5737/1048576) (by norm_num) hx10
  have hc10 : (-9033759399/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8986154621/10000000000) := cos_encl2 _ (5515/2048) (isub (-9033759399/10000000000) (-8986154621/10000000000) (imul_py (-4505012219/5000000000) (-4504944791/5000000000) pt131.1 hd10.1 (by norm_num)) (imul_px (-23734961/10000000000) (23734961/10000000000) pt131.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (428877927/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (175497441/400000000) := sin_encl2 _ (5515/2048) (iadd (428877927/1000000000) (175497441/400000000) (imul_nn (2169037591/5000000000) (4338140113/10000000000) pt131.2 hd10.1 (by norm_num)) (imul_nx (-6161989/1250000000) (6161989/1250000000) pt131.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-531678007/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-519446933/2000000000) := imul_px (-531678007/2000000000) (-519446933/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1239569833/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (64555163/500000000) := imul_nn (1239569833/10000000000) (64555163/500000000) hp10 hs10 (by norm_num)
  have hS10 : (2628321487/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (619610441/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (29938171011/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7610674753/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1467149/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1473267/524288) := imul_nn (1467149/524288) (1473267/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5743/2048) (3059/524288) (by norm_num) hx11
  have hc11 : (-4727760653/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9416732433/10000000000) := cos_encl2 _ (5743/2048) (isub (-4727760653/5000000000) (-9416732433/10000000000) (imul_py (-4718103589/5000000000) (-9436046561/10000000000) pt132.1 hd11.1 (by norm_num)) (imul_px (-1207133/625000000) (1207133/625000000) pt132.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3255173459/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3365342407/10000000000) := sin_encl2 _ (5743/2048) (iadd (3255173459/10000000000) (3365342407/10000000000) (imul_nn (2586117/7812500) (1655143053/5000000000) pt132.2 hd11.1 (by norm_num)) (imul_nx (-55056301/10000000000) (55056301/10000000000) pt132.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2645122809/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1292689619/5000000000) := imul_px (-2645122809/10000000000) (-1292689619/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (893713179/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (470716721/5000000000) := imul_nn (893713179/10000000000) (470716721/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-8400661/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (512672967/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3083188419/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15692066227/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3041239/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3053609/1048576) := imul_nn (3041239/1048576) (3053609/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (93/32) (6185/1048576) (by norm_num) hx12
  have hc12 : (-243452471/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-971042199/1000000000) := cos_encl2 _ (93/32) (isub (-243452471/250000000) (-971042199/1000000000) (imul_py (-4862172499/5000000000) (-1215521979/1250000000) pt133.1 hd12.1 (by norm_num)) (imul_px (-6876921/5000000000) (6876921/5000000000) pt133.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (284295337/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2389120887/10000000000) := sin_encl2 _ (93/32) (iadd (284295337/1250000000) (2389120887/10000000000) (imul_nn (2331721509/10000000000) (1165881037/5000000000) pt133.2 hd12.1 (by norm_num)) (imul_nx (-57358813/10000000000) (57358813/10000000000) pt133.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2601113883/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2543851243/10000000000) := imul_px (-2601113883/10000000000) (-2543851243/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (148954401/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (319075397/5000000000) := imul_nn (148954401/2500000000) (319075397/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-523583041/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-507794569/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (15713850897/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2001392703/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1569601/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1576127/524288) := imul_nn (1569601/524288) (1576127/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3) (3263/524288) (by norm_num) hx13
  have hc13 : (-9908707823/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9890950377/10000000000) := cos_encl2 _ (3) (isub (-9908707823/10000000000) (-9890950377/10000000000) (imul_py (-9899924967/10000000000) (-9899733233/10000000000) pt134.1 hd13.1 (by norm_num)) (imul_px (-1097857/1250000000) (1097857/1250000000) pt134.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1349558797/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1472814033/10000000000) := sin_encl2 _ (3) (iadd (1349558797/10000000000) (1472814033/10000000000) (imul_nn (1411172749/10000000000) (1411200081/10000000000) pt134.2 hd13.1 (by norm_num)) (imul_nx (-481359/78125000) (481359/78125000) pt134.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-634125069/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-310214917/1250000000) := imul_px (-634125069/2500000000) (-310214917/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (169307601/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (377021229/10000000000) := imul_nn (169307601/5000000000) (377021229/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5154415481/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1128224403/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7941579249/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (32399304477/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1614915/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1621437/524288) := imul_nn (1614915/524288) (1621437/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6321/2048) (3261/524288) (by norm_num) hx14
  have hc14 : (-1997643301/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4990582117/5000000000) := cos_encl2 _ (6321/2048) (isub (-1997643301/2000000000) (-4990582117/5000000000) (imul_py (-499239347/500000000) (-9984593799/10000000000) pt135.1 hd14.1 (by norm_num)) (imul_px (-685913/2000000000) (685913/2000000000) pt135.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (24463713/500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (613492959/10000000000) := sin_encl2 _ (6321/2048) (iadd (24463713/500000000) (613492959/10000000000) (imul_nn (137844569/2500000000) (551388943/10000000000) pt135.2 hd14.1 (by norm_num)) (imul_nx (-3881501/625000000) (3881501/625000000) pt135.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2458146009/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1203140473/5000000000) := imul_px (-2458146009/10000000000) (-1203140473/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (11795531/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (150983439/10000000000) := imul_nn (11795531/1000000000) (150983439/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-761256149/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3459589279/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (15942136153/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8137571979/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3314011/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3327653/1048576) := imul_nn (3314011/1048576) (3327653/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3243/1024) (6821/1048576) (by norm_num) hx15
  have hc15 : (-4999213279/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9994910917/10000000000) := cos_encl2 _ (3243/1024) (isub (-4999213279/5000000000) (-9994910917/10000000000) (imul_py (-2499193623/2500000000) (-9996562983/10000000000) pt136.1 hd15.1 (by norm_num)) (imul_nx (-826033/5000000000) (826033/5000000000) pt136.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-159498587/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-188933511/10000000000) := sin_encl2 _ (3243/1024) (iadd (-159498587/5000000000) (-188933511/10000000000) (imul_py (-25396803/1000000000) (-50792531/2000000000) pt136.2 hd15.1 (by norm_num)) (imul_nx (-8128643/1250000000) (8128643/1250000000) pt136.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-296512821/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-116081231/500000000) := imul_px (-296512821/1250000000) (-116081231/500000000) hp15 hc15 (by norm_num)
  have hi15 : (-7568131/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-21942801/5000000000) := imul_px (-7568131/1000000000) (-21942801/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-4992332029/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4620401589/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (7952147749/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (16253201157/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3393329/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3407055/1048576) := imul_nn (3393329/1048576) (3407055/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6641/2048) (6863/1048576) (by norm_num) hx16
  have hc16 : (-1244444899/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4971068349/5000000000) := cos_encl2 _ (6641/2048) (isub (-1244444899/1250000000) (-4971068349/5000000000) (imul_py (-4974477247/5000000000) (-2487185349/2500000000) pt137.1 hd16.1 (by norm_num)) (imul_nx (-3302349/5000000000) (3302349/5000000000) pt137.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-537113659/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-235993139/2500000000) := sin_encl2 _ (6641/2048) (iadd (-537113659/5000000000) (-235993139/2500000000) (imul_py (-201822149/2000000000) (-1009089129/10000000000) pt137.2 hd16.1 (by norm_num)) (imul_nx (-65116573/10000000000) (65116573/10000000000) pt137.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2282323357/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1115201877/5000000000) := imul_px (-2282323357/10000000000) (-1115201877/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-49253569/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-2647117/125000000) := imul_px (-49253569/2000000000) (-2647117/125000000) hp16 hs16 (by norm_num)
  have hS16 : (-2453397483/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2867801733/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31562323151/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (16147316477/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3467411/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3481453/1048576) := imul_nn (3467411/1048576) (3481453/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3393/1024) (7021/1048576) (by norm_num) hx17
  have hc17 : (-4932047633/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9840969751/10000000000) := cos_encl2 _ (3393/1024) (isub (-4932047633/5000000000) (-9840969751/10000000000) (imul_py (-492632147/500000000) (-9852422077/10000000000) pt138.1 hd17.1 (by norm_num)) (imul_nx (-5726163/5000000000) (5726163/5000000000) pt138.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-888179403/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-822189423/5000000000) := sin_encl2 _ (3393/1024) (iadd (-888179403/5000000000) (-822189423/5000000000) (imul_py (-1710387997/10000000000) (-342069931/2000000000) pt138.2 hd17.1 (by norm_num)) (imul_nx (-65970809/10000000000) (65970809/10000000000) pt138.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2189684543/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-427345047/2000000000) := imul_px (-2189684543/10000000000) (-427345047/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (-197162807/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-178518269/5000000000) := imul_px (-197162807/5000000000) (-178518269/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-7228335979/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-13607932167/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (31167997537/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (31189059/9765625) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3537463/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3551689/1048576) := imul_nn (3537463/1048576) (3551689/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6923/2048) (7113/1048576) (by norm_num) hx18
  have hc18 : (-9732320203/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9700008607/10000000000) := cos_encl2 _ (6923/2048) (isub (-9732320203/10000000000) (-9700008607/10000000000) (imul_py (-9716276181/10000000000) (-9716052629/10000000000) pt139.1 hd18.1 (by norm_num)) (imul_nx (-8022011/5000000000) (8022011/5000000000) pt139.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1215534619/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2299194383/10000000000) := sin_encl2 _ (6923/2048) (iadd (-1215534619/5000000000) (-2299194383/10000000000) (imul_py (-118257951/500000000) (-2365104601/10000000000) pt139.2 hd18.1 (by norm_num)) (imul_nx (-32955109/5000000000) (32955109/5000000000) pt139.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-104790801/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1021107459/5000000000) := imul_px (-104790801/500000000) (-1021107459/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-104704197/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-121016621/2500000000) := imul_px (-104704197/2000000000) (-121016621/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (-8276243989/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-3130029417/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3830559569/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (7863382483/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (1801827/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1809309/524288) := imul_nn (1801827/524288) (1809309/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7053/2048) (3741/524288) (by norm_num) hx19
  have hc19 : (-1913583361/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9525193403/10000000000) := cos_encl2 _ (7053/2048) (isub (-1913583361/2000000000) (-9525193403/10000000000) (imul_py (-9546676619/10000000000) (-9546433589/10000000000) pt140.1 hd19.1 (by norm_num)) (imul_nx (-10620093/5000000000) (10620093/5000000000) pt140.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3044856671/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-581708469/2000000000) := sin_encl2 _ (7053/2048) (iadd (-3044856671/10000000000) (-581708469/2000000000) (imul_py (-1488368699/5000000000) (-1488330809/5000000000) pt140.2 hd19.1 (by norm_num)) (imul_nx (-68119273/10000000000) (68119273/10000000000) pt140.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2002072649/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-243475573/1250000000) := imul_px (-2002072649/10000000000) (-243475573/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-318565911/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-148691787/2500000000) := imul_px (-318565911/5000000000) (-148691787/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-18554560627/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-17597951669/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3000734473/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (964336337/312500000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (916511/262144) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (920289/262144) := imul_nn (916511/262144) (920289/262144) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7175/2048) (1889/262144) (by norm_num) hx20
  have hc20 : (-1172253793/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1865354381/2000000000) := cos_encl2 _ (7175/2048) (isub (-1172253793/1250000000) (-1865354381/2000000000) (imul_py (-1870504507/2000000000) (-4676139857/5000000000) pt141.1 hd20.1 (by norm_num)) (imul_nx (-25507809/10000000000) (25507809/10000000000) pt141.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-721442691/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3472333683/10000000000) := sin_encl2 _ (7175/2048) (iadd (-721442691/2000000000) (-3472333683/10000000000) (imul_py (-1769909761/5000000000) (-13827061/39062500) pt141.2 hd20.1 (by norm_num)) (imul_nx (-67393933/10000000000) (67393933/10000000000) pt141.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1909588233/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-463804133/2500000000) := imul_px (-1909588233/10000000000) (-463804133/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-183628441/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-690692441/10000000000) := imul_px (-183628441/2500000000) (-690692441/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1023207443/500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-19453168201/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (14636415483/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (30168070343/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (1862949/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1870555/524288) := imul_nn (1862949/524288) (1870555/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1823/512) (3803/524288) (by norm_num) hx21
  have hc21 : (-1145582113/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2276350033/2500000000) := cos_encl2 _ (1823/512) (isub (-1145582113/1250000000) (-2276350033/2500000000) (imul_py (-9135148681/10000000000) (-1826981671/2000000000) pt142.1 hd21.1 (by norm_num)) (imul_nx (-29508223/10000000000) (29508223/10000000000) pt142.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4134316557/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-250105203/625000000) := sin_encl2 _ (1823/512) (iadd (-4134316557/10000000000) (-250105203/625000000) (imul_py (-2034026707/5000000000) (-4067946391/10000000000) pt142.2 hd21.1 (by norm_num)) (imul_nx (-66263143/10000000000) (66263143/10000000000) pt142.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1818392119/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1764167693/10000000000) := imul_px (-1818392119/10000000000) (-1764167693/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-820304429/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-155064911/2000000000) := imul_px (-820304429/10000000000) (-155064911/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-22282540979/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-10608667947/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (28452526537/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (7348186447/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3783079/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3798617/1048576) := imul_nn (3783079/1048576) (3798617/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (1851/512) (7769/1048576) (by norm_num) hx22
  have hc22 : (-446646303/500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1773018313/2000000000) := cos_encl2 _ (1851/512) (isub (-446646303/500000000) (-1773018313/2000000000) (imul_py (-4449565471/5000000000) (-8898886683/10000000000) pt143.1 hd22.1 (by norm_num)) (imul_nx (-16897559/5000000000) (16897559/5000000000) pt143.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-4627235699/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2247620737/5000000000) := sin_encl2 _ (1851/512) (iadd (-4627235699/10000000000) (-2247620737/5000000000) (imul_py (-912260237/2000000000) (-1140293997/2500000000) pt143.2 hd22.1 (by norm_num)) (imul_nx (-32967257/5000000000) (32967257/5000000000) pt143.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-172914719/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-335014139/2000000000) := imul_px (-172914719/1000000000) (-335014139/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-895694373/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-42469089/500000000) := imul_px (-895694373/10000000000) (-42469089/500000000) hp22 hs22 (by norm_num)
  have hS22 : (-24011688169/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-22892406589/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (6889208041/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (3567920501/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (119917/32768) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (120403/32768) := imul_nn (119917/32768) (120403/32768) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3755/1024) (243/32768) (by norm_num) hx23
  have hc23 : (-8688430657/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-215345097/250000000) := cos_encl2 _ (3755/1024) (isub (-8688430657/10000000000) (-215345097/250000000) (imul_py (-865123621/1000000000) (-8650998327/10000000000) pt144.1 hd23.1 (by norm_num)) (imul_nx (-37194447/10000000000) (37194447/10000000000) pt144.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5079742501/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-990258681/2000000000) := sin_encl2 _ (3755/1024) (iadd (-5079742501/10000000000) (-990258681/2000000000) (imul_py (-501558691/1000000000) (-1253862249/2500000000) pt144.2 hd23.1 (by norm_num)) (imul_nx (-64155591/10000000000) (64155591/10000000000) pt144.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-164256973/1000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1589052561/10000000000) := imul_px (-164256973/1000000000) (-1589052561/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-240084533/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-913401973/10000000000) := imul_px (-240084533/2500000000) (-913401973/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-25654257899/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-489629183/200000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (1662280877/625000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (5525992407/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3889495/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3905193/1048576) := imul_nn (3889495/1048576) (3905193/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (1903/512) (7849/1048576) (by norm_num) hx24
  have hc24 : (-1686306641/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4174928083/5000000000) := cos_encl2 _ (1903/512) (isub (-1686306641/2000000000) (-4174928083/5000000000) (imul_py (-8390812223/10000000000) (-2097644287/2500000000) pt145.1 hd24.1 (by norm_num)) (imul_nx (-20360491/5000000000) (20360491/5000000000) pt145.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-687858763/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-672137587/1250000000) := sin_encl2 _ (1903/512) (iadd (-687858763/1250000000) (-672137587/1250000000) (imul_py (-1360015401/2500000000) (-1359977299/2500000000) pt145.2 hd24.1 (by norm_num)) (imul_nx (-125617/20000000) (125617/20000000) pt145.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-311673339/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-301084561/2000000000) := imul_px (-311673339/2000000000) (-301084561/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1017073561/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-60590939/625000000) := imul_px (-1017073561/10000000000) (-60590939/625000000) hp24 hs24 (by norm_num)
  have hS24 : (-13606312297/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-5197376391/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (25579420471/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (26660507011/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (3939533/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3955507/1048576) := imul_nn (3939533/1048576) (3955507/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (3855/1024) (7987/1048576) (by norm_num) hx25
  have hc25 : (-8165438077/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-8076309171/10000000000) := cos_encl2 _ (3855/1024) (isub (-8165438077/10000000000) (-8076309171/10000000000) (imul_py (-8120991417/10000000000) (-8120755831/10000000000) pt146.1 hd25.1 (by norm_num)) (imul_nx (-2222333/500000000) (2222333/500000000) pt146.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-1474263093/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5773167963/10000000000) := sin_encl2 _ (3855/1024) (iadd (-1474263093/2500000000) (-5773167963/10000000000) (imul_py (-2917597403/5000000000) (-5835025529/10000000000) pt146.2 hd25.1 (by norm_num)) (imul_nx (-30928783/5000000000) (30928783/5000000000) pt146.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1476808779/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1424411627/10000000000) := imul_px (-1476808779/10000000000) (-1424411627/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-66659151/625000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-509104307/5000000000) := imul_px (-66659151/625000000) (-509104307/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-28689433373/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-13705646791/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (4902574811/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (25642298397/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2971773/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (1993767/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (2001881/524288) := imul_nn (1993767/524288) (2001881/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (1951/512) (4057/524288) (by norm_num) hx26
  have hc26 : (-1578539131/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7796482499/10000000000) := cos_encl2 _ (1951/512) (isub (-1578539131/2000000000) (-7796482499/10000000000) (imul_py (-784470651/1000000000) (-1961117911/2500000000) pt147.1 hd26.1 (by norm_num)) (imul_nx (-9597829/2000000000) (9597829/2000000000) pt147.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-3131181333/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3070385267/5000000000) := sin_encl2 _ (1951/512) (iadd (-3131181333/5000000000) (-3070385267/5000000000) (imul_py (-6201659437/10000000000) (-6201473763/10000000000) pt147.2 hd26.1 (by norm_num)) (imul_nx (-60703229/10000000000) (60703229/10000000000) pt147.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-87377801/625000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1346292109/10000000000) := imul_px (-87377801/625000000) (-1346292109/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-110926153/1000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-13254809/125000000) := imul_px (-110926153/1000000000) (-13254809/125000000) hp26 hs26 (by norm_num)
  have hS26 : (-30087478189/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-28757585691/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (936144501/400000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (24581913677/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (182049/1048576) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (4033531/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4049925/1048576) := imul_nn (4033531/1048576) (4049925/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (3947/1024) (8197/1048576) (by norm_num) hx27
  have hc27 : (-3807907021/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7513328353/10000000000) := cos_encl2 _ (3947/1024) (isub (-3807907021/5000000000) (-7513328353/10000000000) (imul_py (-7564686767/10000000000) (-1891113907/2500000000) pt148.1 hd27.1 (by norm_num)) (imul_nx (-2045091/400000000) (2045091/400000000) pt148.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3299717213/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6480964213/10000000000) := sin_encl2 _ (3947/1024) (iadd (-3299717213/5000000000) (-6480964213/10000000000) (imul_py (-6540299239/10000000000) (-32700497/50000000) pt148.2 hd27.1 (by norm_num)) (imul_nx (-59135187/10000000000) (59135187/10000000000) pt148.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-52888921/400000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1271269063/10000000000) := imul_px (-52888921/400000000) (-1271269063/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-229152763/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-54829557/500000000) := imul_px (-229152763/2000000000) (-54829557/500000000) hp27 hs27 (by norm_num)
  have hS27 : (-15704850607/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-15014427377/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (2225784871/1000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (23485322537/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (357131/2097152) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (4077931/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4094613/1048576) := imul_nn (4077931/1048576) (4094613/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7981/2048) (8341/1048576) (by norm_num) hx28
  have hc28 : (-7334644757/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7225346497/10000000000) := cos_encl2 _ (7981/2048) (isub (-7334644757/10000000000) (-7225346497/10000000000) (imul_py (-7280110791/10000000000) (-7279880463/10000000000) pt149.1 hd28.1 (by norm_num)) (imul_nx (-27266983/5000000000) (27266983/5000000000) pt149.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3456781997/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6797526393/10000000000) := sin_encl2 _ (7981/2048) (iadd (-3456781997/5000000000) (-6797526393/10000000000) (imul_py (-6855653643/10000000000) (-856929593/1250000000) pt149.2 hd28.1 (by norm_num)) (imul_nx (-57910351/10000000000) (57910351/10000000000) pt149.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1249041089/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-239761619/2000000000) := imul_px (-1249041089/10000000000) (-239761619/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (-1177333843/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1127825451/10000000000) := imul_px (-1177333843/10000000000) (-1127825451/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-32658742303/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-31227662849/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (21080514867/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (11178748543/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (350535/2097152) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (2060413/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (2068867/524288) := imul_nn (2060413/524288) (2068867/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8065/2048) (4227/524288) (by norm_num) hx29
  have hc29 : (-352525549/500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1733754419/2500000000) := cos_encl2 _ (8065/2048) (isub (-352525549/500000000) (-1733754419/2500000000) (imul_py (-3496438983/5000000000) (-699265069/1000000000) pt150.1 hd29.1 (by norm_num)) (imul_nx (-28816507/5000000000) (28816507/5000000000) pt150.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7204781581/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1772947753/2500000000) := sin_encl2 _ (8065/2048) (iadd (-7204781581/10000000000) (-1772947753/2500000000) (imul_py (-3574201231/5000000000) (-7148170131/10000000000) pt150.2 hd29.1 (by norm_num)) (imul_nx (-56379119/10000000000) (56379119/10000000000) pt150.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-147309951/1250000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-225815273/2000000000) := imul_px (-147309951/1250000000) (-225815273/2000000000) hp29 hc29 (by norm_num)
  have hi29 : (-75266603/625000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-577300159/5000000000) := imul_px (-75266603/625000000) (-577300159/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-33837221911/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-16178369607/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (19876249219/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (165647631/78125000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (167625/1048576) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1377113/8388608) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4162673/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4179855/1048576) := imul_nn (4162673/1048576) (4179855/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8147/2048) (8591/1048576) (by norm_num) hx30
  have hc30 : (-1690486997/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1660024083/2500000000) := cos_encl2 _ (8147/2048) (isub (-1690486997/2500000000) (-1660024083/2500000000) (imul_py (-1340226923/2000000000) (-1340181941/2000000000) pt151.1 hd30.1 (by norm_num)) (imul_nx (-60813373/10000000000) (60813373/10000000000) pt151.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-7477489309/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7367435177/10000000000) := sin_encl2 _ (8147/2048) (iadd (-7477489309/10000000000) (-7367435177/10000000000) (imul_py (-1484517361/2000000000) (-7422337681/10000000000) pt151.2 hd30.1 (by norm_num)) (imul_nx (-6862813/1250000000) (6862813/1250000000) pt151.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1110072909/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1061483523/10000000000) := imul_px (-1110072909/10000000000) (-1061483523/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-306884877/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-588877831/5000000000) := imul_px (-306884877/2500000000) (-588877831/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-1747364741/500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-33418222737/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (18648709711/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (10012570553/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1317505/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (338333/2097152) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (1050679/262144) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (1054921/262144) := imul_nn (1050679/262144) (1054921/262144) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8225/2048) (2121/262144) (by norm_num) hx31
  have hc31 : (-1295144821/2000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6351360437/10000000000) := cos_encl2 _ (8225/2048) (isub (-1295144821/2000000000) (-6351360437/10000000000) (imul_py (-6413647237/10000000000) (-1282687461/2000000000) pt152.1 hd31.1 (by norm_num)) (imul_nx (-15519217/2500000000) (15519217/2500000000) pt152.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-308970161/400000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1190659/1562500) := sin_encl2 _ (8225/2048) (iadd (-308970161/400000000) (-1190659/1562500) (imul_py (-7672361379/10000000000) (-3836055123/5000000000) pt152.2 hd31.1 (by norm_num)) (imul_nx (-25946323/5000000000) (25946323/5000000000) pt152.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1044726927/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-997537271/10000000000) := imul_px (-1044726927/10000000000) (-997537271/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-623075971/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-598411249/5000000000) := imul_px (-623075971/5000000000) (-598411249/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-35992021747/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-4301970001/1250000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (17402557769/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (1176769913/625000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2590297/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2661395/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (4241527/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4258697/1048576) := imul_nn (4241527/1048576) (4258697/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8301/2048) (8585/1048576) (by norm_num) hx32
  have hc32 : (-6189301229/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6059654331/10000000000) := cos_encl2 _ (8301/2048) (isub (-6189301229/10000000000) (-6059654331/10000000000) (imul_py (-95696569/156250000) (-765546893/1250000000) pt153.1 hd32.1 (by norm_num)) (imul_nx (-64720813/10000000000) (64720813/10000000000) pt153.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-3977587359/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-785462229/1000000000) := sin_encl2 _ (8301/2048) (iadd (-3977587359/5000000000) (-785462229/1000000000) (imul_py (-7905030977/10000000000) (-7904766031/10000000000) pt153.2 hd32.1 (by norm_num)) (imul_nx (-50143741/10000000000) (50143741/10000000000) pt153.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-981818161/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-18711453/200000000) := imul_px (-981818161/10000000000) (-18711453/200000000) hp32 hc32 (by norm_num)
  have hi32 : (-1261941327/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1212704453/10000000000) := imul_px (-1261941327/10000000000) (-1212704453/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-9243459977/2500000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-17675666329/5000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (8070308221/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (3523122831/2000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (636921/4194304) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1309121/8388608) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (2139661/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2148339/524288) := imul_nn (2139661/524288) (2148339/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8375/2048) (4339/524288) (by norm_num) hx33
  have hc33 : (-5902224217/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-288380191/500000000) := cos_encl2 _ (8375/2048) (isub (-5902224217/10000000000) (-288380191/500000000) (imul_py (-1458753483/2500000000) (-1166962821/2000000000) pt154.1 hd33.1 (by norm_num)) (imul_nx (-13442057/2000000000) (13442057/2000000000) pt154.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-816941187/1000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8072552769/10000000000) := sin_encl2 _ (8375/2048) (iadd (-816941187/1000000000) (-8072552769/10000000000) (imul_py (-4060560689/5000000000) (-8120843261/10000000000) pt154.2 hd33.1 (by norm_num)) (imul_nx (-12072623/2500000000) (12072623/2500000000) pt154.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-460548739/5000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-175166511/2000000000) := imul_px (-460548739/5000000000) (-175166511/2000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1274913387/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-306461953/2500000000) := imul_px (-1274913387/10000000000) (-306461953/2500000000) hp33 hs33 (by norm_num)
  have hS33 : (-18947468693/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-36227165213/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (2973140611/2000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (16389766343/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2507013/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (1288523/8388608) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (539439/131072) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (541649/131072) := imul_nn (539439/131072) (541649/131072) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4223/1024) (1105/131072) (by norm_num) hx34
  have hc34 : (-56201503/100000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-273984767/500000000) := cos_encl2 _ (4223/1024) (isub (-56201503/100000000) (-273984767/500000000) (imul_py (-1110004287/2000000000) (-1109964841/2000000000) pt155.1 hd34.1 (by norm_num)) (imul_nx (-14025773/2000000000) (14025773/2000000000) pt155.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-4182639261/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-516962763/625000000) := sin_encl2 _ (4223/1024) (iadd (-4182639261/5000000000) (-516962763/625000000) (imul_py (-8318489171/10000000000) (-8318193559/10000000000) pt155.2 hd34.1 (by norm_num)) (imul_nx (-46789351/10000000000) (46789351/10000000000) pt155.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-863277069/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-204707197/2500000000) := imul_px (-863277069/10000000000) (-204707197/2500000000) hp34 hc34 (by norm_num)
  have hi34 : (-1284939501/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1235992781/10000000000) := imul_px (-1284939501/10000000000) (-1235992781/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-7751642891/2000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-37045994001/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (6790381777/5000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (7576886781/5000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2468143/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (39651/262144) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (543917/131072) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (546131/131072) := imul_nn (543917/131072) (546131/131072) hT hL35 (by norm_num)
  have hd35 := dtrig _ (2129/512) (1107/131072) (by norm_num) hx35
  have hc35 : (-5334328427/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-5190507559/10000000000) := cos_encl2 _ (2129/512) (isub (-5334328427/10000000000) (-5190507559/10000000000) (imul_py (-2631255919/5000000000) (-1315581037/2500000000) pt156.1 hd35.1 (by norm_num)) (imul_nx (-71816589/10000000000) (71816589/10000000000) pt156.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8547737473/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8458542587/10000000000) := sin_encl2 _ (2129/512) (iadd (-8547737473/10000000000) (-8458542587/10000000000) (imul_py (-8503291667/10000000000) (-8502988393/10000000000) pt156.2 hd35.1 (by norm_num)) (imul_nx (-22222903/5000000000) (22222903/5000000000) pt156.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-32274087/400000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-763590031/10000000000) := imul_px (-32274087/400000000) (-763590031/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1292901377/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1244359771/10000000000) := imul_px (-1292901377/10000000000) (-1244359771/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-3956506663/1000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-1181549501/312500000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (12287862177/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (13909413791/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2430945/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2499969/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (4385563/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4403429/1048576) := imul_nn (4385563/1048576) (4403429/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8583/2048) (8933/1048576) (by norm_num) hx36
  have hc36 : (-5055430387/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-122687807/250000000) := cos_encl2 _ (8583/2048) (isub (-5055430387/10000000000) (-122687807/250000000) (imul_py (-124539043/250000000) (-4981380947/10000000000) pt157.1 hd36.1 (by norm_num)) (imul_nx (-73868667/10000000000) (73868667/10000000000) pt157.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8713312031/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-862811981/1000000000) := sin_encl2 _ (8583/2048) (iadd (-8713312031/10000000000) (-862811981/1000000000) (imul_py (-4335436623/5000000000) (-1734111719/2000000000) pt157.2 hd36.1 (by norm_num)) (imul_nx (-8487757/2000000000) (8487757/2000000000) pt157.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-75330849/1000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-711077001/10000000000) := imul_px (-75330849/1000000000) (-711077001/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-324592143/2500000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-125017671/1000000000) := imul_px (-324592143/2500000000) (-125017671/1000000000) hp36 hs36 (by norm_num)
  have hS36 : (-503979689/125000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-38520661033/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (2197898721/2000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (12659237081/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (299413/2097152) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (615961/4194304) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (4419347/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4437229/1048576) := imul_nn (4419347/1048576) (4437229/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8649/2048) (8941/1048576) (by norm_num) hx37
  have hc37 : (-4774856141/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-578019393/1250000000) := cos_encl2 _ (8649/2048) (isub (-4774856141/10000000000) (-578019393/1250000000) (imul_py (-2349795533/5000000000) (-4699420219/10000000000) pt158.1 hd37.1 (by norm_num)) (imul_nx (-3010603/400000000) (3010603/400000000) pt158.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8866954369/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-2196622129/2500000000) := sin_encl2 _ (8649/2048) (iadd (-8866954369/10000000000) (-2196622129/2500000000) (imul_py (-4413440943/5000000000) (-8826560999/10000000000) pt158.2 hd37.1 (by norm_num)) (imul_nx (-40072483/10000000000) (40072483/10000000000) pt158.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-701218883/10000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-330098191/5000000000) := imul_px (-701218883/10000000000) (-330098191/5000000000) hp37 hc37 (by norm_num)
  have hi37 : (-162771287/1250000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-156807237/1250000000) := imul_px (-162771287/1250000000) (-156807237/1250000000) hp37 hs37 (by norm_num)
  have hS37 : (-41019594003/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-7836171483/2000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (9687323309/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (2280955837/2000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (590279/4194304) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2429183/16777216) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (2225993/524288) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (2235063/524288) := imul_nn (2225993/524288) (2235063/524288) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8713/2048) (4535/524288) (by norm_num) hx38
  have hc38 : (-4499085207/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-2171876057/5000000000) := cos_encl2 _ (8713/2048) (isub (-4499085207/10000000000) (-2171876057/5000000000) (imul_py (-884300273/2000000000) (-1105333989/2500000000) pt159.1 hd38.1 (by norm_num)) (imul_nx (-38791921/5000000000) (38791921/5000000000) pt159.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-2251913943/2500000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-8930829791/10000000000) := sin_encl2 _ (8713/2048) (iadd (-2251913943/2500000000) (-8930829791/10000000000) (imul_py (-4484705277/5000000000) (-8969075009/10000000000) pt159.2 hd38.1 (by norm_num)) (imul_nx (-19122609/5000000000) (19122609/5000000000) pt159.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-651425201/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-611311353/10000000000) := imul_px (-651425201/10000000000) (-611311353/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1304223793/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1256866759/10000000000) := imul_px (-1304223793/10000000000) (-1256866759/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-10417754801/2500000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-621752637/156250000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (2095774879/2500000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (5073956213/5000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2328285/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (598973/4194304) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (4483777/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4501823/1048576) := imul_nn (4483777/1048576) (4501823/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8775/2048) (9023/1048576) (by norm_num) hx39
  have hc39 : (-169051203/400000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4069530339/10000000000) := cos_encl2 _ (8775/2048) (isub (-169051203/400000000) (-4069530339/10000000000) (imul_py (-4147981993/10000000000) (-4147828421/10000000000) pt160.1 hd39.1 (by norm_num)) (imul_nx (-39149041/5000000000) (39149041/5000000000) pt160.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-228370693/250000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-9063104043/10000000000) := sin_encl2 _ (8775/2048) (iadd (-228370693/250000000) (-9063104043/10000000000) (imul_py (-9099134321/10000000000) (-4549398721/5000000000) pt160.2 hd39.1 (by norm_num)) (imul_nx (-35693399/10000000000) (35693399/10000000000) pt160.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-120707877/2000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-112951117/2000000000) := imul_px (-120707877/2000000000) (-112951117/2000000000) hp39 hc39 (by norm_num)
  have hi39 : (-1304510871/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1257746767/10000000000) := imul_px (-1304510871/10000000000) (-1257746767/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-42274558589/10000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-40356924353/10000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (1415717729/2000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (8890165659/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (2296725/16777216) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2363883/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (4514763/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4533301/1048576) := imul_nn (4514763/1048576) (4533301/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (2209/512) (9269/1048576) (by norm_num) hx40
  have hc40 : (-791330433/2000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-3793522653/10000000000) := cos_encl2 _ (2209/512) (isub (-791330433/2000000000) (-3793522653/10000000000) (imul_py (-387516311/1000000000) (-968752927/2500000000) pt161.1 hd40.1 (by norm_num)) (imul_nx (-16297811/2000000000) (16297811/2000000000) pt161.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9252883391/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1148001673/1250000000) := sin_encl2 _ (2209/512) (iadd (-9252883391/10000000000) (-1148001673/1250000000) (imul_py (-9218628471/10000000000) (-576141769/625000000) pt161.2 hd40.1 (by norm_num)) (imul_nx (-856373/250000000) (856373/250000000) pt161.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-278742993/5000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-4057157/78125000) := imul_px (-278742993/5000000000) (-4057157/78125000) hp40 hc40 (by norm_num)
  have hi40 : (-651858263/5000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-12572499/100000000) := imul_px (-651858263/5000000000) (-12572499/100000000) hp40 hs40 (by norm_num)
  have hS40 : (-1713281783/400000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-40876240449/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (5774872119/10000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (7632915759/10000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (566589/4194304) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (583269/4194304) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (568123/131072) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (570437/131072) := imul_nn (568123/131072) (570437/131072) hT hL41 (by norm_num)
  have hd41 := dtrig _ (8895/2048) (1157/131072) (by norm_num) hx41
  have hc41 : (-3690342481/10000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1762774641/5000000000) := cos_encl2 _ (8895/2048) (isub (-3690342481/10000000000) (-1762774641/5000000000) (imul_py (-1804008083/5000000000) (-3607875597/10000000000) pt162.1 hd41.1 (by norm_num)) (imul_nx (-16465263/2000000000) (16465263/2000000000) pt162.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9358274577/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-929421379/1000000000) := sin_encl2 _ (8895/2048) (iadd (-9358274577/10000000000) (-929421379/1000000000) (imul_py (-4663212931/5000000000) (-1865212501/2000000000) pt162.2 hd41.1 (by norm_num)) (imul_nx (-6369743/2000000000) (6369743/2000000000) pt162.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-25659351/500000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-238125019/5000000000) := imul_px (-25659351/500000000) (-238125019/5000000000) hp41 hc41 (by norm_num)
  have hi41 : (-260276387/2000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-1255512069/10000000000) := imul_px (-260276387/2000000000) (-1255512069/10000000000) hp41 hs41 (by norm_num)
  have hS41 : (-8669046319/2000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-41352490487/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (559186273/1250000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (637740369/1000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (1118553/8388608) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2303399/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (4573999/1048576) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (4592849/1048576) := imul_nn (4573999/1048576) (4592849/1048576) hT hL42 (by norm_num)
  have hd42 := dtrig _ (1119/256) (9425/1048576) (by norm_num) hx42
  have hc42 : (-3431778447/10000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-3262244277/10000000000) := cos_encl2 _ (1119/256) (isub (-3431778447/10000000000) (-3262244277/10000000000) (imul_py (-1673539483/5000000000) (-1673471879/5000000000) pt163.1 hd42.1 (by norm_num)) (imul_nx (-84699481/10000000000) (84699481/10000000000) pt163.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9453304143/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4696376923/5000000000) := sin_encl2 _ (1119/256) (iadd (-9453304143/10000000000) (-4696376923/5000000000) (imul_py (-9423219323/10000000000) (-4711419333/5000000000) pt163.2 hd42.1 (by norm_num)) (imul_nx (-1504241/500000000) (1504241/500000000) pt163.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-471160117/10000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-434993877/10000000000) := imul_px (-471160117/10000000000) (-434993877/10000000000) hp42 hc42 (by norm_num)
  have hi42 : (-10383001/80000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1252447723/10000000000) := imul_px (-10383001/80000000) (-1252447723/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-1369262241/312500000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-10446871091/2500000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (3175615059/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (5124955967/10000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (2208909/16777216) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (71087/524288) := rpow_mid 43 (by norm_num) rp165 rp166 h1 h2
  have hx43 : (4603275/1048576) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (4621941/1048576) := imul_nn (4603275/1048576) (4621941/1048576) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9009/2048) (9333/1048576) (by norm_num) hx43
  have hc43 : (-3168218477/10000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-1499378903/5000000000) := cos_encl2 _ (9009/2048) (isub (-3168218477/10000000000) (-1499378903/5000000000) (imul_py (-3083549213/10000000000) (-308342707/1000000000) pt164.1 hd43.1 (by norm_num)) (imul_nx (-5291829/625000000) (5291829/625000000) pt164.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-9540159391/10000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-4742445723/5000000000) := sin_encl2 _ (9009/2048) (iadd (-9540159391/10000000000) (-4742445723/5000000000) (imul_py (-4756356911/5000000000) (-1902467403/2000000000) pt164.2 hd43.1 (by norm_num)) (imul_nx (-27445569/10000000000) (27445569/10000000000) pt164.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-53696429/1250000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-1233813/31250000) := imul_px (-53696429/1250000000) (-1233813/31250000) hp43 hc43 (by norm_num)
  have hi43 : (-323382049/2500000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-1248792533/10000000000) := imul_px (-323382049/2500000000) (-1248792533/10000000000) hp43 hs43 (by norm_num)
  have hS43 : (-5530745393/1250000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-10545576131/2500000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (1882086863/10000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (1938081717/5000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have e1 := imul_nx (19443405991/10000000000) (2592536903/1250000000) hM hS43 (by norm_num)
  have e2 := imul_nn (109837413/500000000) (181695161/400000000) hT hI43 (by norm_num)
  have e3 := icmul (-2308946447/1250000000) (-53053959/31250000) (((43:ℕ)):ℝ) (by positivity) hr43 (by norm_num)
  have hPR : (126743307/400000000) ≤ PRe 43 σ t ∧ PRe 43 σ t ≤ (8305407369/10000000000) := iadd (126743307/400000000) (8305407369/10000000000) (iadd (21640154251/10000000000) (25282674249/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2592536903/500000000) (-49234658561/10000000000) hT hS43 (by norm_num)
  have f2 := imul_py (-181695161/1000000000) (-867524413/10000000000) hM hI43 (by norm_num)
  have f3 := icmul (-13905428107/2500000000) (-53698078919/10000000000) (((43:ℕ)):ℝ) (by positivity) hi43 (by norm_num)
  have hPI : (339358159/1250000000) ≤ PIm 43 σ t ∧ PIm 43 σ t ≤ (8204005477/10000000000) := isub (339358159/1250000000) (8204005477/10000000000) (isub (-50983213647/10000000000) (-47417706951/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (126743307/400000000)^2 ≤ PRe 43 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (339358159/1250000000)^2 ≤ PIm 43 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 43 σ t (17/32) (69/128) (75/64) (71087/524288) (126743307/400000000) (339358159/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp43.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (93/80) ≤ t) (h4 : t ≤ (747/640)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (747/640) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp167 rp168 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (848771/1048576) := imul_nn (844925/1048576) (848771/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (827/1024) (1923/1048576) (by norm_num) hx2
  have hc2 : (6898958871/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3462737897/5000000000) := cos_encl2 _ (827/1024) (isub (6898958871/10000000000) (3462737897/5000000000) (imul_nn (21600661/31250000) (1382444629/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-13252649/10000000000) (13252649/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3606866577/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3619549089/5000000000) := sin_encl2 _ (827/1024) (iadd (3606866577/5000000000) (3619549089/5000000000) (imul_nn (7226409589/10000000000) (7226421743/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2535287/2000000000) (2535287/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1180586151/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4766237909/10000000000) := imul_nn (1180586151/2500000000) (4766237909/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1234451983/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1245519629/2500000000) := imul_nn (1234451983/2500000000) (1245519629/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3680586151/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14766237909/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1234451983/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1245519629/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp169 rp170 h1 h2
  have hx3 : (669587/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (672365/524288) := imul_nn (669587/524288) (672365/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2621/2048) (1389/524288) (by norm_num) hx3
  have hc3 : (568764209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (144729471/500000000) := cos_encl2 _ (2621/2048) (isub (568764209/2000000000) (144729471/500000000) (imul_nn (2869200197/10000000000) (717302567/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1586197/625000000) (1586197/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9571907353/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9587143813/10000000000) := sin_encl2 _ (2621/2048) (iadd (9571907353/10000000000) (9587143813/10000000000) (imul_nn (9579508773/10000000000) (9579542393/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-380071/500000000) (380071/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1559468021/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (400247749/2500000000) := imul_nn (1559468021/10000000000) (400247749/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2624476573/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5302628003/10000000000) := imul_nn (2624476573/5000000000) (5302628003/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (130254501/80000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3273445781/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5093380539/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10284706519/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp171 rp172 h1 h2
  have hx4 : (1689703/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1696665/1048576) := imul_nn (1689703/1048576) (1696665/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3307/2048) (3481/1048576) (by norm_num) hx4
  have hc4 : (-472521543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-203094213/5000000000) := cos_encl2 _ (3307/2048) (isub (-472521543/10000000000) (-203094213/5000000000) (imul_py (-109839049/2500000000) (-439353773/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33165347/10000000000) (33165347/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497207511/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4995901097/5000000000) := sin_encl2 _ (3307/2048) (iadd (2497207511/2500000000) (4995901097/5000000000) (imul_nn (9990288593/10000000000) (1998068729/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1458549/10000000000) (1458549/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-223807059/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-23789529/1250000000) := imul_px (-223807059/10000000000) (-23789529/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (4680183823/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1183139633/2500000000) := imul_nn (4680183823/10000000000) (1183139633/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (8029002783/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16176912673/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14866944901/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15017265051/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp173 rp174 h1 h2
  have hx5 : (1961369/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1969767/1048576) := imul_nn (1961369/1048576) (1969767/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3839/2048) (4199/1048576) (by norm_num) hx5
  have hc5 : (-94652753/312500000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2952440091/10000000000) := cos_encl2 _ (3839/2048) (isub (-94652753/312500000) (-2952440091/10000000000) (imul_py (-747669021/2500000000) (-2990652103/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9553003/2500000000) (9553003/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2382566659/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9554295343/10000000000) := sin_encl2 _ (3839/2048) (iadd (2382566659/2500000000) (9554295343/10000000000) (imul_nn (4771121367/5000000000) (1908463849/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5988049/5000000000) (5988049/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-159002843/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-76526477/625000000) := imul_px (-159002843/1250000000) (-76526477/625000000) hp5 hc5 (by norm_num)
  have hi5 : (988088101/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1003114063/2500000000) := imul_nn (988088101/2500000000) (1003114063/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (7392991411/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14952489041/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3763859461/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19029721303/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp175 rp176 h1 h2
  have hx6 : (545917/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (548227/262144) := imul_nn (545917/262144) (548227/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2137/1024) (1155/262144) (by norm_num) hx6
  have hc6 : (-1243348397/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4896704479/10000000000) := cos_encl2 _ (2137/1024) (isub (-1243348397/2500000000) (-4896704479/10000000000) (imul_py (-987014597/2000000000) (-2467512541/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38320603/10000000000) (38320603/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8675588319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (217979009/250000000) := sin_encl2 _ (2137/1024) (iadd (8675588319/10000000000) (217979009/250000000) (imul_nn (8697332129/10000000000) (173948331/200000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2174381/1000000000) (2174381/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-473282919/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1838028511/10000000000) := imul_px (-473282919/2500000000) (-1838028511/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3256471521/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3318964881/10000000000) := imul_nn (3256471521/10000000000) (3318964881/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6446425573/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1311446053/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11037884413/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2793585773/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp177 rp178 h1 h2
  have hx7 : (1185919/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1190785/524288) := imul_nn (1185919/524288) (1190785/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2321/1024) (2433/524288) (by norm_num) hx7
  have hc7 : (-3222827581/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6374349741/10000000000) := cos_encl2 _ (2321/1024) (isub (-3222827581/5000000000) (-6374349741/10000000000) (imul_py (-3205018481/5000000000) (-6409967941/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-178091/50000000) (178091/50000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3822774493/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3852562101/5000000000) := sin_encl2 _ (2321/1024) (iadd (3822774493/5000000000) (3852562101/5000000000) (imul_nn (7675295271/10000000000) (7675377917/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5949257/2000000000) (5949257/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-564477409/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2199240509/10000000000) := imul_px (-564477409/2500000000) (-2199240509/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1318911083/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2699100983/10000000000) := imul_nn (1318911083/5000000000) (2699100983/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1063494151/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10915220021/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1544599437/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25047787167/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp179 rp180 h1 h2
  have hx8 : (316847/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (318161/131072) := imul_nn (316847/131072) (318161/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4961/2048) (657/131072) (by norm_num) hx8
  have hc8 : (-7556159147/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7490019261/10000000000) := cos_encl2 _ (4961/2048) (isub (-7556159147/10000000000) (-7490019261/10000000000) (imul_py (-376156823/500000000) (-1880760487/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-33022687/10000000000) (33022687/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6550258561/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3312880477/5000000000) := sin_encl2 _ (4961/2048) (iadd (6550258561/10000000000) (3312880477/5000000000) (imul_nn (52703747/80000000) (329402557/500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-18854907/5000000000) (18854907/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-615771189/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1201089507/5000000000) := imul_px (-615771189/2500000000) (-1201089507/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2100781467/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2159802419/10000000000) := imul_nn (2100781467/10000000000) (2159802419/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4085928377/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8513041007/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26814372459/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13603794793/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp181 rp182 h1 h2
  have hx9 : (2678349/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2689459/1048576) := imul_nn (2678349/1048576) (2689459/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2621/1024) (5555/1048576) (by norm_num) hx9
  have hc9 : (-1676529699/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-416214363/500000000) := cos_encl2 _ (2621/1024) (isub (-1676529699/2000000000) (-416214363/500000000) (imul_py (-8353526489/10000000000) (-4176704633/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-14561003/5000000000) (14561003/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2726406493/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5541398429/10000000000) := sin_encl2 _ (2621/1024) (iadd (2726406493/5000000000) (5541398429/10000000000) (imul_nn (5497067137/10000000000) (2748572139/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44254151/10000000000) (44254151/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-512879277/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-500639917/2000000000) := imul_px (-512879277/2000000000) (-500639917/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (327943493/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1695209111/10000000000) := imul_nn (327943493/2000000000) (1695209111/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (5607460369/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3004920711/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7113522481/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (28902798697/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp183 rp184 h1 h2
  have hx10 : (2806733/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2818099/1048576) := imul_nn (2806733/1048576) (2818099/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5493/2048) (5683/1048576) (by norm_num) hx10
  have hc10 : (-8986939119/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4469368993/5000000000) := cos_encl2 _ (5493/2048) (isub (-8986939119/10000000000) (-4469368993/5000000000) (imul_py (-8962904371/10000000000) (-4481386367/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6008687/2500000000) (6008687/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4386033663/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4483251859/10000000000) := sin_encl2 _ (5493/2048) (iadd (4386033663/10000000000) (4483251859/10000000000) (imul_nn (886922039/2000000000) (4434675327/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12144133/2500000000) (12144133/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-519492817/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-253747029/1000000000) := imul_px (-519492817/2000000000) (-253747029/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (622539229/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (161972357/1250000000) := imul_nn (622539229/5000000000) (161972357/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (752499071/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (868092783/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14849584191/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30198577553/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp185 rp186 h1 h2
  have hx11 : (730633/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (733687/262144) := imul_nn (730633/262144) (733687/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (715/256) (1527/262144) (by norm_num) hx11
  have hc11 : (-1883667093/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-234459469/250000000) := cos_encl2 _ (715/256) (isub (-1883667093/2000000000) (-234459469/250000000) (imul_py (-4699218419/5000000000) (-9398277387/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-19898627/10000000000) (19898627/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (13129859/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (694158891/2000000000) := sin_encl2 _ (715/256) (iadd (13129859/39062500) (694158891/2000000000) (imul_nn (3415990201/10000000000) (1708024079/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54746297/10000000000) (54746297/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2585822161/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-315882727/1250000000) := imul_px (-2585822161/10000000000) (-315882727/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (181141567/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (95291331/1000000000) := imul_nn (181141567/2000000000) (95291331/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (424174123/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (236327329/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30604876217/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31151490863/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp187 rp188 h1 h2
  have hx12 : (3029025/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3041247/1048576) := imul_nn (3029025/1048576) (3041247/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (741/256) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4855302523/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9681935441/10000000000) := cos_encl2 _ (741/256) (isub (-4855302523/5000000000) (-9681935441/10000000000) (imul_py (-9696352577/10000000000) (-969618791/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-14252469/10000000000) (14252469/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2389005583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (156379121/625000000) := sin_encl2 _ (741/256) (iadd (2389005583/10000000000) (156379121/625000000) (imul_nn (2445514993/10000000000) (1222778263/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-5650941/1000000000) (5650941/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1271951047/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2487623469/10000000000) := imul_px (-1271951047/5000000000) (-2487623469/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (613818011/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (13109401/200000000) := imul_nn (613818011/10000000000) (13109401/200000000) hp12 hs12 (by norm_num)
  have hS12 : (-2119727971/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1542314153/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7804673557/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (31806960913/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp189 rp190 h1 h2
  have hx13 : (3126595/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3139261/1048576) := imul_nn (3126595/1048576) (3139261/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6119/2048) (6333/1048576) (by norm_num) hx13
  have hc13 : (-9891213577/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1974505733/2000000000) := cos_encl2 _ (6119/2048) (isub (-9891213577/10000000000) (-1974505733/2000000000) (imul_py (-4940980619/5000000000) (-2470445251/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-9252339/10000000000) (9252339/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (368057351/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (795811959/5000000000) := sin_encl2 _ (6119/2048) (iadd (368057351/2500000000) (795811959/5000000000) (imul_nn (153191269/1000000000) (191492579/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29841643/5000000000) (29841643/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-620447081/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1213976743/5000000000) := imul_px (-620447081/2500000000) (-1213976743/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (362065751/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (399351771/10000000000) := imul_nn (362065751/10000000000) (399351771/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-920303259/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3970267639/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (31580759979/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8051578171/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp191 rp192 h1 h2
  have hx14 : (1608465/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1615087/524288) := imul_nn (1608465/524288) (1615087/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (787/256) (3311/524288) (by norm_num) hx14
  have hc14 : (-998156397/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-997286181/1000000000) := cos_encl2 _ (787/256) (isub (-998156397/1000000000) (-997286181/1000000000) (imul_py (-997731237/1000000000) (-997711341/1000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10629/25000000) (10629/25000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (610206979/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (736238477/10000000000) := sin_encl2 _ (787/256) (iadd (610206979/10000000000) (736238477/10000000000) (imul_nn (134643203/2000000000) (673229441/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-15752259/2500000000) (15752259/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2406380291/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1177607907/5000000000) := imul_px (-2406380291/10000000000) (-1177607907/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (28821599/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (35498841/2000000000) := imul_nn (28821599/2000000000) (35498841/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3503948293/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6325483453/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (15862433987/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32383806889/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp193 rp194 h1 h2
  have hx15 : (1650349/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1657171/524288) := imul_nn (1650349/524288) (1657171/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1615/512) (3411/524288) (by norm_num) hx15
  have hc15 : (-625001221/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499538723/2500000000) := cos_encl2 _ (1615/512) (isub (-625001221/625000000) (-2499538723/2500000000) (imul_py (-399967721/400000000) (-9998981403/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-826511/10000000000) (826511/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-192093209/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-12396339/2000000000) := sin_encl2 _ (1615/512) (iadd (-192093209/10000000000) (-12396339/2000000000) (imul_py (-127038797/10000000000) (-127036107/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-16263603/2500000000) (16263603/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-464562847/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2273760443/10000000000) := imul_px (-464562847/2000000000) (-2273760443/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-44619597/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-14095753/10000000000) := imul_px (-44619597/10000000000) (-14095753/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-9330710821/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1074905487/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (31680248377/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1011553473/312500000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp195 rp196 h1 h2
  have hx16 : (1689703/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1696665/524288) := imul_nn (1689703/524288) (1696665/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3307/1024) (3481/524288) (by norm_num) hx16
  have hc16 : (-2491805447/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4977672551/5000000000) := cos_encl2 _ (3307/1024) (isub (-2491805447/2500000000) (-4977672551/5000000000) (imul_py (-9961393227/10000000000) (-9961173663/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-5828561/10000000000) (5828561/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-944002353/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-12682907/156250000) := sin_encl2 _ (3307/1024) (iadd (-944002353/10000000000) (-12682907/156250000) (imul_py (-219465969/2500000000) (-35113781/400000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-66138477/10000000000) (66138477/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-559008569/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1092755211/5000000000) := imul_px (-559008569/2500000000) (-1092755211/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-211776327/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-17819493/1000000000) := imul_px (-211776327/10000000000) (-17819493/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (-11566745097/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-5392377159/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (629369441/200000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (16095758103/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (24434209/50000000) (5331546569/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (18291049379/5000000000) (18786767661/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (-559008569/156250000) (-1092755211/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (2846196071/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (7936915139/10000000000) := iadd (2846196071/5000000000) (7936915139/10000000000) (iadd (20734470279/5000000000) (42905081891/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-13500560293/10000000000) (-6268638447/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-7419138501/5000000000) (-14259151397/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (-211776327/625000000) (-17819493/62500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (112803437/312500000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (284471067/500000000) := isub (112803437/312500000) (284471067/500000000) (isub (5926493/78125000) (575250027/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2846196071/5000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (112803437/312500000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (69/128) (35/64) (747/640) (940945/4194304) (2846196071/5000000000) (112803437/312500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (747/640) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  refine ⟨18, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (747/640) ≤ t ∧ t ≤ (75/64) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp167 rp168 h1 h2
  have hx2 : (212025/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (212935/262144) := imul_nn (212025/262144) (212935/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (415/512) (455/262144) (by norm_num) hx2
  have hc2 : (6878434069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3451800129/5000000000) := cos_encl2 _ (415/512) (isub (6878434069/10000000000) (3451800129/5000000000) (imul_nn (6891011973/10000000000) (3445511177/5000000000) pt123.1 hd2.1 (by norm_num)) (imul_px (-786119/625000000) (786119/625000000) pt123.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3617334889/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1451720403/2000000000) := sin_encl2 _ (415/512) (iadd (3617334889/5000000000) (1451720403/2000000000) (imul_nn (3623315219/5000000000) (1449328271/2000000000) pt123.2 hd2.1 (by norm_num)) (imul_px (-598033/500000000) (598033/500000000) pt123.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (941659071/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4751182769/10000000000) := imul_nn (941659071/2000000000) (4751182769/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4952139073/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (499550141/1000000000) := imul_nn (4952139073/10000000000) (499550141/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (2941659071/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14751182769/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4952139073/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (499550141/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp169 rp170 h1 h2
  have hx3 : (1344169/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1349975/1048576) := imul_nn (1344169/1048576) (1349975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2631/2048) (2903/1048576) (by norm_num) hx3
  have hc3 : (2795830731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2848960733/10000000000) := cos_encl2 _ (2631/2048) (isub (2795830731/10000000000) (2848960733/10000000000) (imul_nn (2822390323/10000000000) (2822401141/10000000000) pt124.1 hd3.1 (by norm_num)) (imul_px (-3319949/1250000000) (3319949/1250000000) pt124.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2396396831/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9601251821/10000000000) := sin_encl2 _ (2631/2048) (iadd (2396396831/2500000000) (9601251821/10000000000) (imul_nn (9593401189/10000000000) (2398359489/2500000000) pt124.2 hd3.1 (by norm_num)) (imul_px (-1562773/2000000000) (1562773/2000000000) pt124.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1533151541/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (157575387/1000000000) := imul_nn (1533151541/10000000000) (157575387/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (5256454841/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5310431111/10000000000) := imul_nn (5256454841/10000000000) (5310431111/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1015090431/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16326936639/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5104296957/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10305932521/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp171 rp172 h1 h2
  have hx4 : (1696201/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1703479/1048576) := imul_nn (1696201/1048576) (1703479/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (415/256) (3639/1048576) (by norm_num) hx4
  have hc4 : (-268711253/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-468098837/10000000000) := cos_encl2 _ (415/256) (isub (-268711253/5000000000) (-468098837/10000000000) (imul_py (-251381093/5000000000) (-502759157/10000000000) pt125.1 hd4.1 (by norm_num)) (imul_px (-216627/62500000) (216627/62500000) pt125.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2496387143/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (998909831/1000000000) := sin_encl2 _ (415/256) (iadd (2496387143/2500000000) (998909831/1000000000) (imul_nn (9987293369/10000000000) (9987353513/10000000000) pt125.2 hd4.1 (by norm_num)) (imul_nx (-1744797/10000000000) (1744797/10000000000) pt125.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-12727351/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-54830961/2500000000) := imul_px (-12727351/500000000) (-54830961/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1169661579/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4731277853/10000000000) := imul_nn (1169661579/2500000000) (4731277853/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3996724969/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3221522559/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1488724023/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7518605187/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp173 rp174 h1 h2
  have hx5 : (984883/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (988877/524288) := imul_nn (984883/524288) (988877/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3855/2048) (1997/524288) (by norm_num) hx5
  have hc5 : (-3101389781/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3028854837/10000000000) := cos_encl2 _ (3855/2048) (isub (-3101389781/10000000000) (-3028854837/10000000000) (imul_py (-3065133427/10000000000) (-3065111191/10000000000) pt126.1 hd5.1 (by norm_num)) (imul_px (-18128177/5000000000) (18128177/5000000000) pt126.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (190138391/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9530338637/10000000000) := sin_encl2 _ (3855/2048) (iadd (190138391/200000000) (9530338637/10000000000) (imul_nn (1189824321/1250000000) (9518663619/10000000000) pt126.2 hd5.1 (by norm_num)) (imul_nx (-5837509/5000000000) (5837509/5000000000) pt126.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1302470813/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1256114037/10000000000) := imul_px (-1302470813/10000000000) (-1256114037/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1971334999/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4002395307/10000000000) := imul_nn (1971334999/5000000000) (4002395307/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14684429063/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7425749379/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4707477557/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19039605681/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp175 rp176 h1 h2
  have hx6 : (2192907/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2202101/1048576) := imul_nn (2192907/1048576) (2202101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1073/512) (4597/1048576) (by norm_num) hx6
  have hc6 : (-5049261731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-994667433/2000000000) := cos_encl2 _ (1073/512) (isub (-5049261731/10000000000) (-994667433/2000000000) (imul_py (-626415441/1250000000) (-626409421/1250000000) pt127.1 hd6.1 (by norm_num)) (imul_px (-37938203/10000000000) (37938203/10000000000) pt127.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8631653509/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4337838183/5000000000) := sin_encl2 _ (1073/512) (iadd (8631653509/10000000000) (4337838183/5000000000) (imul_nn (2163405839/2500000000) (8653706519/10000000000) pt127.2 hd6.1 (by norm_num)) (imul_nx (-21969847/10000000000) (21969847/10000000000) pt127.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-480502757/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-93339669/500000000) := imul_px (-480502757/2500000000) (-93339669/500000000) hp6 hc6 (by norm_num)
  have hi6 : (3239980137/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3302412617/10000000000) := imul_nn (3239980137/10000000000) (3302412617/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2552483607/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6492352689/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4413978073/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11171009149/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp177 rp178 h1 h2
  have hx7 : (2381569/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2391295/1048576) := imul_nn (2381569/1048576) (2391295/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4661/2048) (4863/1048576) (by norm_num) hx7
  have hc7 : (-1629071531/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6445578593/10000000000) := cos_encl2 _ (4661/2048) (isub (-1629071531/2500000000) (-6445578593/10000000000) (imul_py (-810120901/1250000000) (-6480897509/10000000000) pt128.1 hd7.1 (by norm_num)) (imul_px (-8829729/2500000000) (8829729/2500000000) pt128.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1896360387/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7645637249/10000000000) := sin_encl2 _ (4661/2048) (iadd (1896360387/2500000000) (7645637249/10000000000) (imul_nn (475968653/625000000) (7615580349/10000000000) pt128.2 hd7.1 (by norm_num)) (imul_nx (-300569/100000000) (300569/100000000) pt128.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-18261213/80000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1111907733/5000000000) := imul_px (-18261213/80000000) (-1111907733/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2617084253/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (535652547/2000000000) := imul_nn (2617084253/10000000000) (535652547/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1047976641/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1345111239/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12343487309/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25020281033/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp179 rp180 h1 h2
  have hx8 : (636249/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (638887/262144) := imul_nn (636249/262144) (638887/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4981/2048) (1319/262144) (by norm_num) hx8
  have hc8 : (-3809945127/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1888559999/2500000000) := cos_encl2 _ (4981/2048) (isub (-3809945127/5000000000) (-1888559999/2500000000) (imul_py (-3793556573/5000000000) (-474188569/625000000) pt129.1 hd8.1 (by norm_num)) (imul_px (-8194277/2500000000) (8194277/2500000000) pt129.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3238006183/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (102381957/156250000) := sin_encl2 _ (4981/2048) (iadd (3238006183/5000000000) (102381957/156250000) (imul_nn (814273447/1250000000) (3257135019/5000000000) pt129.2 hd8.1 (by norm_num)) (imul_nx (-3817521/1000000000) (3817521/1000000000) pt129.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-496771843/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2422775717/10000000000) := imul_px (-496771843/2000000000) (-2422775717/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (83078777/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (133493979/625000000) := imul_nn (83078777/400000000) (133493979/625000000) hp8 hs8 (by norm_num)
  have hS8 : (1599181439/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1667622839/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26763944043/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27156184697/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp181 rp182 h1 h2
  have hx9 : (2689149/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2700163/1048576) := imul_nn (2689149/1048576) (2700163/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5263/2048) (5507/1048576) (by norm_num) hx9
  have hc9 : (-8437872551/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4190459287/5000000000) := cos_encl2 _ (5263/2048) (isub (-8437872551/10000000000) (-4190459287/5000000000) (imul_py (-8409453551/10000000000) (-4204668787/5000000000) pt130.1 hd9.1 (by norm_num)) (imul_px (-28419/10000000) (28419/10000000) pt130.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1073392081/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5455365991/10000000000) := sin_encl2 _ (5263/2048) (iadd (1073392081/2000000000) (5455365991/10000000000) (imul_nn (1352781471/2500000000) (10568751/19531250) pt130.2 hd9.1 (by norm_num)) (imul_nx (-44165479/10000000000) (44165479/10000000000) pt130.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1290645187/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2520229209/10000000000) := imul_px (-1290645187/5000000000) (-2520229209/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1613900703/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (417222577/2500000000) := imul_nn (1613900703/10000000000) (417222577/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (5414616821/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2908942493/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14188922373/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5765015001/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp183 rp184 h1 h2
  have hx10 : (2817943/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2829417/1048576) := imul_nn (2817943/1048576) (2829417/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5515/2048) (5737/1048576) (by norm_num) hx10
  have hc10 : (-9033759399/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8986154621/10000000000) := cos_encl2 _ (5515/2048) (isub (-9033759399/10000000000) (-8986154621/10000000000) (imul_py (-4505012219/5000000000) (-4504944791/5000000000) pt131.1 hd10.1 (by norm_num)) (imul_px (-23734961/10000000000) (23734961/10000000000) pt131.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (428877927/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (175497441/400000000) := sin_encl2 _ (5515/2048) (iadd (428877927/1000000000) (175497441/400000000) (imul_nn (2169037591/5000000000) (4338140113/10000000000) pt131.2 hd10.1 (by norm_num)) (imul_nx (-6161989/1250000000) (6161989/1250000000) pt131.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2610996389/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1275465307/5000000000) := imul_px (-2610996389/10000000000) (-1275465307/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1217470519/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (253617107/2000000000) := imul_nn (1217470519/10000000000) (253617107/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (175226277/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (816738593/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (5919063053/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1504658027/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp185 rp186 h1 h2
  have hx11 : (1467149/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1473267/524288) := imul_nn (1467149/524288) (1473267/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5743/2048) (3059/524288) (by norm_num) hx11
  have hc11 : (-4727760653/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9416732433/10000000000) := cos_encl2 _ (5743/2048) (isub (-4727760653/5000000000) (-9416732433/10000000000) (imul_py (-4718103589/5000000000) (-9436046561/10000000000) pt132.1 hd11.1 (by norm_num)) (imul_px (-1207133/625000000) (1207133/625000000) pt132.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3255173459/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3365342407/10000000000) := sin_encl2 _ (5743/2048) (iadd (3255173459/10000000000) (3365342407/10000000000) (imul_nn (2586117/7812500) (1655143053/5000000000) pt132.2 hd11.1 (by norm_num)) (imul_nx (-55056301/10000000000) (55056301/10000000000) pt132.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1298015803/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2537396449/10000000000) := imul_px (-1298015803/5000000000) (-2537396449/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (877126501/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (923961247/10000000000) := imul_nn (877126501/10000000000) (923961247/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (103794413/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (729557923/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15236220883/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31017121787/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp187 rp188 h1 h2
  have hx12 : (3041239/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3053609/1048576) := imul_nn (3041239/1048576) (3053609/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (93/32) (6185/1048576) (by norm_num) hx12
  have hc12 : (-243452471/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-971042199/1000000000) := cos_encl2 _ (93/32) (isub (-243452471/250000000) (-971042199/1000000000) (imul_py (-4862172499/5000000000) (-1215521979/1250000000) pt133.1 hd12.1 (by norm_num)) (imul_px (-6876921/5000000000) (6876921/5000000000) pt133.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (284295337/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2389120887/10000000000) := sin_encl2 _ (93/32) (iadd (284295337/1250000000) (2389120887/10000000000) (imul_nn (2331721509/10000000000) (1165881037/5000000000) pt133.2 hd12.1 (by norm_num)) (imul_nx (-57358813/10000000000) (57358813/10000000000) pt133.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-510220937/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2494942647/10000000000) := imul_px (-510220937/2000000000) (-2494942647/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (116872459/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (625881663/10000000000) := imul_nn (116872459/2000000000) (625881663/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2343515859/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-441346181/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31056804061/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (632860069/200000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp189 rp190 h1 h2
  have hx13 : (1569601/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1576127/524288) := imul_nn (1569601/524288) (1576127/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3) (3263/524288) (by norm_num) hx13
  have hc13 : (-9908707823/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9890950377/10000000000) := cos_encl2 _ (3) (isub (-9908707823/10000000000) (-9890950377/10000000000) (imul_py (-9899924967/10000000000) (-9899733233/10000000000) pt134.1 hd13.1 (by norm_num)) (imul_px (-1097857/1250000000) (1097857/1250000000) pt134.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1349558797/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1472814033/10000000000) := sin_encl2 _ (3) (iadd (1349558797/10000000000) (1472814033/10000000000) (imul_nn (1411172749/10000000000) (1411200081/10000000000) pt134.2 hd13.1 (by norm_num)) (imul_nx (-481359/78125000) (481359/78125000) pt134.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2486177777/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2432483943/10000000000) := imul_px (-2486177777/10000000000) (-2432483943/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (165948669/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1443521/39062500) := imul_nn (165948669/5000000000) (1443521/39062500) hp13 hs13 (by norm_num)
  have hS13 : (-1207423409/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4197868667/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (31388701399/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16006272413/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp191 rp192 h1 h2
  have hx14 : (1614915/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1621437/524288) := imul_nn (1614915/524288) (1621437/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6321/2048) (3261/524288) (by norm_num) hx14
  have hc14 : (-1997643301/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4990582117/5000000000) := cos_encl2 _ (6321/2048) (isub (-1997643301/2000000000) (-4990582117/5000000000) (imul_py (-499239347/500000000) (-9984593799/10000000000) pt135.1 hd14.1 (by norm_num)) (imul_px (-685913/2000000000) (685913/2000000000) pt135.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (24463713/500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (613492959/10000000000) := sin_encl2 _ (6321/2048) (iadd (24463713/500000000) (613492959/10000000000) (imul_nn (137844569/2500000000) (551388943/10000000000) pt135.2 hd14.1 (by norm_num)) (imul_nx (-3881501/625000000) (3881501/625000000) pt135.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2407984101/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-471435307/2000000000) := imul_px (-2407984101/10000000000) (-471435307/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (1805441/156250000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (14790241/1000000000) := imul_nn (1805441/156250000) (14790241/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-7237677737/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3277522601/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (31504249623/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8040111809/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp193 rp194 h1 h2
  have hx15 : (3314011/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3327653/1048576) := imul_nn (3314011/1048576) (3327653/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3243/1024) (6821/1048576) (by norm_num) hx15
  have hc15 : (-4999213279/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9994910917/10000000000) := cos_encl2 _ (3243/1024) (isub (-4999213279/5000000000) (-9994910917/10000000000) (imul_py (-2499193623/2500000000) (-9996562983/10000000000) pt136.1 hd15.1 (by norm_num)) (imul_nx (-826033/5000000000) (826033/5000000000) pt136.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-159498587/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-188933511/10000000000) := sin_encl2 _ (3243/1024) (iadd (-159498587/5000000000) (-188933511/10000000000) (imul_py (-25396803/1000000000) (-50792531/2000000000) pt136.2 hd15.1 (by norm_num)) (imul_nx (-8128643/1250000000) (8128643/1250000000) pt136.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-290305527/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-454604541/2000000000) := imul_px (-290305527/1250000000) (-454604541/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-74096973/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-21483441/5000000000) := imul_px (-74096973/10000000000) (-21483441/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-9560121953/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-8828067907/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (628603053/200000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (16058740177/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp195 rp196 h1 h2
  have hx16 : (3393329/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3407055/1048576) := imul_nn (3393329/1048576) (3407055/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6641/2048) (6863/1048576) (by norm_num) hx16
  have hc16 : (-1244444899/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4971068349/5000000000) := cos_encl2 _ (6641/2048) (isub (-1244444899/1250000000) (-4971068349/5000000000) (imul_py (-4974477247/5000000000) (-2487185349/2500000000) pt137.1 hd16.1 (by norm_num)) (imul_nx (-3302349/5000000000) (3302349/5000000000) pt137.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-537113659/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-235993139/2500000000) := sin_encl2 _ (6641/2048) (iadd (-537113659/5000000000) (-235993139/2500000000) (imul_py (-201822149/2000000000) (-1009089129/10000000000) pt137.2 hd16.1 (by norm_num)) (imul_nx (-65116573/10000000000) (65116573/10000000000) pt137.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2233417903/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2182610763/10000000000) := imul_px (-2233417903/10000000000) (-2182610763/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-60247709/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-25903947/1250000000) := imul_px (-60247709/2500000000) (-25903947/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (-737096241/625000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-1101067867/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15594580907/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (15955124389/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp197 rp198 h1 h2
  have hx17 : (3467411/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3481453/1048576) := imul_nn (3467411/1048576) (3481453/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3393/1024) (7021/1048576) (by norm_num) hx17
  have hc17 : (-4932047633/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9840969751/10000000000) := cos_encl2 _ (3393/1024) (isub (-4932047633/5000000000) (-9840969751/10000000000) (imul_py (-492632147/500000000) (-9852422077/10000000000) pt138.1 hd17.1 (by norm_num)) (imul_nx (-5726163/5000000000) (5726163/5000000000) pt138.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-888179403/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-822189423/5000000000) := sin_encl2 _ (3393/1024) (iadd (-888179403/5000000000) (-822189423/5000000000) (imul_py (-1710387997/10000000000) (-342069931/2000000000) pt138.2 hd17.1 (by norm_num)) (imul_nx (-65970809/10000000000) (65970809/10000000000) pt138.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1070874657/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-522487499/2500000000) := imul_px (-1070874657/5000000000) (-522487499/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-2410583/62500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-17461031/500000000) := imul_px (-2410583/62500000) (-17461031/500000000) hp17 hs17 (by norm_num)
  have hS17 : (-1393528917/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-6550314333/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (15401734267/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (15780514079/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp199 rp200 h1 h2
  have hx18 : (3537463/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3551689/1048576) := imul_nn (3537463/1048576) (3551689/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6923/2048) (7113/1048576) (by norm_num) hx18
  have hc18 : (-9732320203/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9700008607/10000000000) := cos_encl2 _ (6923/2048) (isub (-9732320203/10000000000) (-9700008607/10000000000) (imul_py (-9716276181/10000000000) (-9716052629/10000000000) pt139.1 hd18.1 (by norm_num)) (imul_nx (-8022011/5000000000) (8022011/5000000000) pt139.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1215534619/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2299194383/10000000000) := sin_encl2 _ (6923/2048) (iadd (-1215534619/5000000000) (-2299194383/10000000000) (imul_py (-118257951/500000000) (-2365104601/10000000000) pt139.2 hd18.1 (by norm_num)) (imul_nx (-32955109/5000000000) (32955109/5000000000) pt139.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-102451031/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-998308367/5000000000) := imul_px (-102451031/500000000) (-998308367/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-511831803/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-23662917/500000000) := imul_px (-511831803/10000000000) (-23662917/500000000) hp18 hs18 (by norm_num)
  have hS18 : (-1598430979/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-75486227/50000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (30291636731/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (15543884909/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_nx (6840939321/10000000000) (3683883897/5000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (17678009873/5000000000) (1138468133/312500000) hT hI18 (by norm_num)
  have e3 := icmul (-922059279/250000000) (-8984775303/2500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (5314587907/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (3929823419/5000000000) := iadd (5314587907/10000000000) (3929823419/5000000000) (iadd (42196959067/10000000000) (875974961/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4682903259/2500000000) (-3524263223/2000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-14329518901/10000000000) (-13725897893/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (-4606486227/5000000000) (-212966253/250000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (3512934977/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (148029381/250000000) := isub (3512934977/10000000000) (148029381/250000000) (isub (-5005715143/10000000000) (-1645898607/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5314587907/10000000000)^2 ≤ PRe 18 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3512934977/10000000000)^2 ≤ PIm 18 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 18 σ t (69/128) (35/64) (75/64) (3532237/16777216) (5314587907/10000000000) (3512934977/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (75/64) ≤ t) (h4 : t ≤ (753/640)) : ZC σ t := by
  refine ⟨43, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (75/64) ≤ t ∧ t ≤ (753/640) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (851739/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (855269/1048576) := imul_nn (851739/1048576) (855269/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1667/2048) (1765/1048576) (by norm_num) hx2
  have hc2 : (1713491563/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1719612683/2500000000) := cos_encl2 _ (1667/2048) (isub (1713491563/2500000000) (1719612683/2500000000) (imul_nn (1716550907/2500000000) (1716553339/2500000000) pt201.1 hd2.1 (by norm_num)) (imul_px (-191209/156250000) (191209/156250000) pt201.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3629292263/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7281709731/10000000000) := sin_encl2 _ (1667/2048) (iadd (3629292263/5000000000) (7281709731/10000000000) (imul_nn (3635070989/5000000000) (7270152279/10000000000) pt201.2 hd2.1 (by norm_num)) (imul_px (-2889363/2500000000) (2889363/2500000000) pt201.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4717021703/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4759578993/10000000000) := imul_nn (4717021703/10000000000) (4759578993/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4995487209/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (503861611/1000000000) := imul_nn (4995487209/10000000000) (503861611/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (14717021703/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14759578993/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4995487209/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (503861611/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (674987/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (677717/524288) := imul_nn (674987/524288) (677717/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1321/1024) (1365/524288) (by norm_num) hx3
  have hc3 : (2745808111/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2795849343/10000000000) := cos_encl2 _ (1321/1024) (isub (2745808111/10000000000) (2795849343/10000000000) (imul_nn (2770824031/10000000000) (2770833423/10000000000) pt202.1 hd3.1 (by norm_num)) (imul_px (-312699/125000000) (312699/125000000) pt202.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9601212369/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9615672837/10000000000) := sin_encl2 _ (1321/1024) (iadd (9601212369/10000000000) (9615672837/10000000000) (imul_nn (120105329/125000000) (4804229443/5000000000) pt202.2 hd3.1 (by norm_num)) (imul_px (-7213951/10000000000) (7213951/10000000000) pt202.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (379674891/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1559707727/10000000000) := imul_nn (379674891/2500000000) (1559707727/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1327601607/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5364251567/10000000000) := imul_nn (1327601607/2500000000) (5364251567/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16235721267/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (50997771/31250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10305893637/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10402867677/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (851739/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (855269/524288) := imul_nn (851739/524288) (855269/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1667/1024) (1765/524288) (by norm_num) hx4
  have hc4 : (-302316303/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-537409821/10000000000) := cos_encl2 _ (1667/1024) (isub (-302316303/5000000000) (-537409821/10000000000) (imul_py (-35688927/625000000) (-114203919/2000000000) pt203.1 hd4.1 (by norm_num)) (imul_px (-16804887/5000000000) (16804887/5000000000) pt203.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2495426107/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9985605667/10000000000) := sin_encl2 _ (1667/1024) (iadd (2495426107/2500000000) (9985605667/10000000000) (imul_nn (249590669/250000000) (1996736667/2000000000) pt203.2 hd4.1 (by norm_num)) (imul_nx (-480583/2500000000) (480583/2500000000) pt203.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-289499173/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-5090817/200000000) := imul_px (-289499173/10000000000) (-5090817/200000000) hp4 hc4 (by norm_num)
  have hi4 : (590971601/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4781125837/10000000000) := imul_nn (590971601/1250000000) (4781125837/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (7973111047/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1606474587/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3006733289/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7591996757/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1977291/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1985589/1048576) := imul_nn (1977291/1048576) (1985589/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1935/1024) (4149/1048576) (by norm_num) hx5
  have hc5 : (-126893637/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-193573079/625000000) := cos_encl2 _ (1935/1024) (isub (-126893637/400000000) (-193573079/625000000) (imul_py (-626953473/2000000000) (-391842853/1250000000) pt204.1 hd5.1 (by norm_num)) (imul_px (-939339/250000000) (939339/250000000) pt204.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4741740417/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1901672487/2000000000) := sin_encl2 _ (1935/1024) (iadd (4741740417/5000000000) (1901672487/2000000000) (imul_nn (4747942233/5000000000) (9495958803/10000000000) pt204.2 hd5.1 (by norm_num)) (imul_nx (-775227/625000000) (775227/625000000) pt204.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1349124939/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-52027897/400000000) := imul_px (-1349124939/10000000000) (-52027897/400000000) hp5 hc5 (by norm_num)
  have hi5 : (995678477/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4043691769/10000000000) := imul_nn (995678477/2500000000) (4043691769/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2919419431/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2952809689/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19016380353/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19227685283/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1100857/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1105351/524288) := imul_nn (1100857/524288) (1105351/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4309/2048) (2247/524288) (by norm_num) hx6
  have hc6 : (-1279972797/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-504602729/1000000000) := cos_encl2 _ (4309/2048) (isub (-1279972797/2500000000) (-504602729/1000000000) (imul_py (-5082982581/10000000000) (-5082935897/10000000000) pt205.1 hd6.1 (by norm_num)) (imul_px (-36908607/10000000000) (36908607/10000000000) pt205.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4294973581/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (345343827/400000000) := sin_encl2 _ (4309/2048) (iadd (4294973581/5000000000) (345343827/400000000) (imul_nn (269116621/312500000) (1722362193/2000000000) pt205.2 hd6.1 (by norm_num)) (imul_nx (-2178471/1000000000) (2178471/1000000000) pt205.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-197636913/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1920778327/10000000000) := imul_px (-197636913/1000000000) (-1920778327/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (204361067/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (833180401/2500000000) := imul_nn (204361067/625000000) (833180401/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (504829121/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6421635059/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (891446297/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22560406887/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1195567/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1200593/524288) := imul_nn (1195567/524288) (1200593/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (585/256) (2513/524288) (by norm_num) hx7
  have hc7 : (-1646888159/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3257525701/5000000000) := cos_encl2 _ (585/256) (isub (-1646888159/2500000000) (-3257525701/5000000000) (imul_py (-51182341/78125000) (-655126439/1000000000) pt206.1 hd7.1 (by norm_num)) (imul_px (-9053247/2500000000) (9053247/2500000000) pt206.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1504727773/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3793264493/5000000000) := sin_encl2 _ (585/256) (iadd (1504727773/2000000000) (3793264493/5000000000) (imul_nn (7555040531/10000000000) (188878183/250000000) pt206.2 hd7.1 (by norm_num)) (imul_nx (-15700833/5000000000) (15700833/5000000000) pt206.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-585741407/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-57055429/250000000) := imul_px (-585741407/2500000000) (-57055429/250000000) hp7 hc7 (by norm_num)
  have hi7 : (2635524521/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (539653423/2000000000) := imul_nn (2635524521/10000000000) (539653423/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (10277762397/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5280526479/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12460840973/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12629337001/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2555217/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2565807/1048576) := imul_nn (2555217/1048576) (2565807/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5001/2048) (5295/1048576) (by norm_num) hx8
  have hc8 : (-768288571/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-476109331/625000000) := cos_encl2 _ (5001/2048) (isub (-768288571/1000000000) (-476109331/625000000) (imul_py (-3825183137/5000000000) (-1912567183/2500000000) pt207.1 hd8.1 (by norm_num)) (imul_px (-8129859/2500000000) (8129859/2500000000) pt207.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6401153487/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6478499789/10000000000) := sin_encl2 _ (5001/2048) (iadd (6401153487/10000000000) (6478499789/10000000000) (imul_nn (402486599/625000000) (1609966923/2500000000) pt207.2 hd8.1 (by norm_num)) (imul_nx (-38632097/10000000000) (38632097/10000000000) pt207.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-254541163/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1241579527/5000000000) := imul_px (-254541163/1000000000) (-1241579527/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (521646277/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2146387351/10000000000) := imul_nn (521646277/2500000000) (2146387351/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7732350767/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (504868369/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13504133527/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27405061353/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2699949/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2710867/1048576) := imul_nn (2699949/1048576) (2710867/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1321/512) (5459/1048576) (by norm_num) hx9
  have hc9 : (-8492217331/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8436660819/10000000000) := cos_encl2 _ (1321/512) (isub (-8492217331/10000000000) (-8436660819/10000000000) (imul_py (-846449643/1000000000) (-211609543/250000000) pt208.1 hd9.1 (by norm_num)) (imul_px (-27720901/10000000000) (27720901/10000000000) pt208.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5280548559/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (671094361/1250000000) := sin_encl2 _ (1321/512) (iadd (5280548559/10000000000) (671094361/1250000000) (imul_nn (5324615643/10000000000) (1331171951/2500000000) pt208.2 hd9.1 (by norm_num)) (imul_nx (-11016771/2500000000) (11016771/2500000000) pt208.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2642895153/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2580917169/10000000000) := imul_px (-2642895153/10000000000) (-2580917169/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (807704537/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (417707641/2500000000) := imul_nn (807704537/5000000000) (417707641/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (2544727807/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1099395347/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (894489879/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29075891917/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2829153/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2840735/1048576) := imul_nn (2829153/1048576) (2840735/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5537/2048) (5791/1048576) (by norm_num) hx10
  have hc10 : (-9079527273/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1129068029/1250000000) := cos_encl2 _ (5537/2048) (isub (-9079527273/10000000000) (-1129068029/1250000000) (imul_py (-9056104807/10000000000) (-4527983349/5000000000) pt209.1 hd10.1 (by norm_num)) (imul_px (-11711233/5000000000) (11711233/5000000000) pt209.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4191025223/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (429111871/1000000000) := sin_encl2 _ (5537/2048) (iadd (4191025223/10000000000) (429111871/1000000000) (imul_nn (4241039627/10000000000) (2120552153/5000000000) pt209.2 hd10.1 (by norm_num)) (imul_nx (-12503601/2500000000) (12503601/2500000000) pt209.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2671858277/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2610642481/10000000000) := imul_px (-2671858277/10000000000) (-2610642481/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1211316347/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (126275969/1000000000) := imul_nn (1211316347/10000000000) (126275969/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2417597337/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1443167127/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1193399699/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30338651607/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (184129/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (184895/65536) := imul_nn (184129/65536) (184895/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2883/1024) (383/65536) (by norm_num) hx11
  have hc11 : (-37076221/39062500) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1890780093/2000000000) := cos_encl2 _ (2883/1024) (isub (-37076221/39062500) (-1890780093/2000000000) (imul_py (-2368196851/2500000000) (-9472625637/10000000000) pt210.1 hd11.1 (by norm_num)) (imul_px (-4681293/2500000000) (4681293/2500000000) pt210.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (629738353/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (26075733/80000000) := sin_encl2 _ (2883/1024) (iadd (629738353/2000000000) (26075733/80000000) (imul_nn (801012959/2500000000) (1602053277/5000000000) pt210.2 hd11.1 (by norm_num)) (imul_nx (-55360071/10000000000) (55360071/10000000000) pt210.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1327595571/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1297791891/5000000000) := imul_px (-1327595571/5000000000) (-1297791891/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (108059807/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (182363071/2000000000) := imul_nn (108059807/1250000000) (182363071/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (-47518761/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (36343809/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30699470931/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15625233481/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3053453/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3065971/1048576) := imul_nn (3053453/1048576) (3065971/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (747/256) (6259/1048576) (by norm_num) hx12
  have hc12 : (-4882119621/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9737591043/10000000000) := cos_encl2 _ (747/256) (isub (-4882119621/5000000000) (-9737591043/10000000000) (imul_py (-9751001999/10000000000) (-4875414143/5000000000) pt211.1 hd12.1 (by norm_num)) (imul_px (-13237243/10000000000) (13237243/10000000000) pt211.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (269925463/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1137925801/5000000000) := sin_encl2 _ (747/256) (iadd (269925463/1250000000) (1137925801/5000000000) (imul_nn (2217607899/10000000000) (2217647407/10000000000) pt211.2 hd12.1 (by norm_num)) (imul_nx (-11640839/2000000000) (11640839/2000000000) pt211.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1304048083/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1275484377/5000000000) := imul_px (-1304048083/5000000000) (-1275484377/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (113140331/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (607895781/10000000000) := imul_nn (113140331/2000000000) (607895781/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2845689971/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1130109141/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (15632586293/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (31858362743/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1575807/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1582209/524288) := imul_nn (1575807/524288) (1582209/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (771/256) (3201/524288) (by norm_num) hx13
  have hc13 : (-4961844701/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9907690431/10000000000) := cos_encl2 _ (771/256) (isub (-4961844701/5000000000) (-9907690431/10000000000) (imul_py (-9915782323/10000000000) (-991559751/1000000000) pt212.1 hd13.1 (by norm_num)) (imul_px (-7907079/10000000000) (7907079/10000000000) pt212.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (617263453/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (677815569/5000000000) := sin_encl2 _ (771/256) (iadd (617263453/5000000000) (677815569/5000000000) (imul_nn (161883369/1250000000) (323772773/2500000000) pt212.2 hd13.1 (by norm_num)) (imul_nx (-30270023/5000000000) (30270023/5000000000) pt212.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1270167683/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2485919551/10000000000) := imul_px (-1270167683/5000000000) (-2485919551/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (309752771/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (347023933/10000000000) := imul_nn (309752771/10000000000) (347023933/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5386025337/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4746137833/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (31574925357/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8051346669/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1621229/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1627923/524288) := imul_nn (1621229/524288) (1627923/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3173/1024) (3347/524288) (by norm_num) hx14
  have hc14 : (-9993515349/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9987828427/10000000000) := cos_encl2 _ (3173/1024) (isub (-9993515349/10000000000) (-9987828427/10000000000) (imul_py (-124884671/125000000) (-624410631/625000000) pt213.1 hd14.1 (by norm_num)) (imul_px (-2741669/10000000000) (2741669/10000000000) pt213.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (365677471/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (246623171/5000000000) := sin_encl2 _ (3173/1024) (iadd (365677471/10000000000) (246623171/5000000000) (imul_nn (42945753/1000000000) (429466283/10000000000) pt213.2 hd14.1 (by norm_num)) (imul_nx (-63780059/10000000000) (63780059/10000000000) pt213.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2459450079/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-481577513/2000000000) := imul_px (-2459450079/10000000000) (-481577513/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (44079163/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (121390193/10000000000) := imul_nn (44079163/5000000000) (121390193/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-980684427/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3577012699/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (31663083683/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32326776869/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3327325/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3340963/1048576) := imul_nn (3327325/1048576) (3340963/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (407/128) (6819/1048576) (by norm_num) hx15
  have hc15 : (-499761077/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4995028371/5000000000) := cos_encl2 _ (407/128) (isub (-499761077/500000000) (-4995028371/5000000000) (imul_py (-9992744791/10000000000) (-9992533491/10000000000) pt214.1 hd15.1 (by norm_num)) (imul_nx (-2476749/10000000000) (2476749/10000000000) pt214.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-222920101/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-63172881/2000000000) := sin_encl2 _ (407/128) (iadd (-222920101/5000000000) (-63172881/2000000000) (imul_py (-380856331/10000000000) (-95212069/2500000000) pt214.2 hd15.1 (by norm_num)) (imul_nx (-64983871/10000000000) (64983871/10000000000) pt214.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-474268437/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2320497089/10000000000) := imul_px (-474268437/2000000000) (-2320497089/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-6610907/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-18342299/2500000000) := imul_px (-6610907/625000000) (-18342299/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-10216817601/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9474522487/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (31557309171/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32253407673/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3406957/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3421075/1048576) := imul_nn (3406957/1048576) (3421075/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1667/512) (7059/1048576) (by norm_num) hx16
  have hc16 : (-4971231139/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2481721443/2500000000) := cos_encl2 _ (1667/512) (isub (-4971231139/5000000000) (-2481721443/2500000000) (imul_py (-4967393293/5000000000) (-1241820183/1250000000) pt215.1 hd16.1 (by norm_num)) (imul_nx (-1918923/2500000000) (1918923/2500000000) pt215.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-30176577/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-268318883/2500000000) := sin_encl2 _ (1667/512) (iadd (-30176577/250000000) (-268318883/2500000000) (imul_py (-45607289/400000000) (-1140156387/10000000000) pt215.2 hd16.1 (by norm_num)) (imul_nx (-13376171/2000000000) (13376171/2000000000) pt215.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-18234567/80000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-139186399/625000000) := imul_px (-18234567/80000000) (-139186399/625000000) hp16 hc16 (by norm_num)
  have hi16 : (-55344119/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-7524281/312500000) := imul_px (-55344119/2000000000) (-7524281/312500000) hp16 hs16 (by norm_num)
  have hS16 : (-3124034619/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-11701504871/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (977518393/312500000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (32012630681/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3481133/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3495379/1048576) := imul_nn (3481133/1048576) (3495379/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6813/2048) (7123/1048576) (by norm_num) hx17
  have hc17 : (-615108647/625000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9816511493/10000000000) := cos_encl2 _ (6813/2048) (isub (-615108647/625000000) (-9816511493/10000000000) (imul_py (-2457309579/2500000000) (-9829011529/10000000000) pt216.1 hd17.1 (by norm_num)) (imul_nx (-3125009/2500000000) (3125009/2500000000) pt216.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-953449537/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-443329037/2500000000) := sin_encl2 _ (6813/2048) (iadd (-953449537/5000000000) (-443329037/2500000000) (imul_py (-46003221/250000000) (-920043191/5000000000) pt216.2 hd17.1 (by norm_num)) (imul_nx (-33385117/5000000000) (33385117/5000000000) pt216.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-546180409/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-532853681/2500000000) := imul_px (-546180409/2500000000) (-532853681/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-10582591/250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-385032111/10000000000) := imul_px (-10582591/250000000) (-385032111/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-917553757/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2766583919/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3857160617/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3162759857/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (443961/131072) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (445767/131072) := imul_nn (443961/131072) (445767/131072) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6951/2048) (903/131072) (by norm_num) hx18
  have hc18 : (-485012049/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1933119029/2000000000) := cos_encl2 _ (6951/2048) (isub (-485012049/500000000) (-1933119029/2000000000) (imul_py (-15129739/15625000) (-1936560633/2000000000) pt217.1 hd18.1 (by norm_num)) (imul_nx (-860401/500000000) (860401/500000000) pt217.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-320560411/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-486200907/2000000000) := sin_encl2 _ (6951/2048) (iadd (-320560411/1250000000) (-486200907/2000000000) (imul_py (-49955471/200000000) (-2497714273/10000000000) pt217.2 hd18.1 (by norm_num)) (imul_nx (-33354869/5000000000) (33354869/5000000000) pt217.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-130556743/625000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-508742399/2500000000) := imul_px (-130556743/625000000) (-508742399/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (-138062791/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-102363491/2000000000) := imul_px (-138062791/2500000000) (-102363491/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (-2096221/1250000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-15867889191/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (7576258443/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (6223156223/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (1809063/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1816409/524288) := imul_nn (1809063/524288) (1816409/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7081/2048) (3673/524288) (by norm_num) hx19
  have hc19 : (-9526854603/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4741544157/5000000000) := cos_encl2 _ (7081/2048) (isub (-9526854603/10000000000) (-4741544157/5000000000) (imul_py (-4752544043/5000000000) (-9504854831/10000000000) pt218.1 hd19.1 (by norm_num)) (imul_nx (-21766517/10000000000) (21766517/10000000000) pt218.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-396695727/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1520155069/5000000000) := sin_encl2 _ (7081/2048) (iadd (-396695727/1250000000) (-1520155069/5000000000) (imul_py (-31069761/100000000) (-1553449927/5000000000) pt218.2 hd19.1 (by norm_num)) (imul_nx (-16647429/2500000000) (16647429/2500000000) pt218.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-498370111/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-484798631/2500000000) := imul_px (-498370111/2500000000) (-484798631/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-664064023/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-621712313/10000000000) := imul_px (-664064023/10000000000) (-621712313/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-4690812111/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-3561416743/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (29640969749/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (15247034401/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3681015/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3695881/1048576) := imul_nn (3681015/1048576) (3695881/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1801/512) (7433/1048576) (by norm_num) hx20
  have hc20 : (-9327491/10000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1855039937/2000000000) := cos_encl2 _ (1801/512) (isub (-9327491/10000000) (-1855039937/2000000000) (imul_py (-9301462191/10000000000) (-4650614247/5000000000) pt219.1 hd20.1 (by norm_num)) (imul_nx (-26028809/10000000000) (26028809/10000000000) pt219.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3737828313/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3605866227/10000000000) := sin_encl2 _ (1801/512) (iadd (-3737828313/10000000000) (-3605866227/10000000000) (imul_py (-1835946699/5000000000) (-1835900571/5000000000) pt219.2 hd20.1 (by norm_num)) (imul_nx (-13186983/2000000000) (13186983/2000000000) pt219.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-189929723/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-368991629/2000000000) := imul_px (-189929723/1000000000) (-368991629/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-761110031/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-143450761/2000000000) := imul_px (-761110031/10000000000) (-143450761/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-10331272837/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-982602093/500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (14439929859/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (29776814997/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (1870315/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1878037/524288) := imul_nn (1870315/524288) (1878037/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7321/2048) (3861/524288) (by norm_num) hx21
  have hc21 : (-9107538333/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9045476551/10000000000) := cos_encl2 _ (7321/2048) (isub (-9107538333/10000000000) (-9045476551/10000000000) (imul_py (-1815326101/2000000000) (-9076384379/10000000000) pt220.1 hd21.1 (by norm_num)) (imul_nx (-7726957/2500000000) (7726957/2500000000) pt220.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-2131919587/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2065019897/5000000000) := sin_encl2 _ (7321/2048) (iadd (-2131919587/5000000000) (-2065019897/5000000000) (imul_py (-1049249097/2500000000) (-209844129/500000000) pt220.2 hd21.1 (by norm_num)) (imul_nx (-33421393/5000000000) (33421393/5000000000) pt220.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1807059021/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1752557523/10000000000) := imul_px (-1807059021/10000000000) (-1752557523/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-846003471/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-160038717/2000000000) := imul_px (-846003471/10000000000) (-160038717/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-4493920939/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-21404599383/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (28033856247/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (7244155353/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3797925/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3813467/1048576) := imul_nn (3797925/1048576) (3813467/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7433/2048) (7771/1048576) (by norm_num) hx22
  have hc22 : (-2217096619/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8798675327/10000000000) := cos_encl2 _ (7433/2048) (isub (-2217096619/2500000000) (-8798675327/10000000000) (imul_py (-1766730439/2000000000) (-1104176201/1250000000) pt221.1 hd22.1 (by norm_num)) (imul_nx (-34734281/10000000000) (34734281/10000000000) pt221.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1188079749/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4621257839/10000000000) := sin_encl2 _ (7433/2048) (iadd (-1188079749/2500000000) (-4621257839/10000000000) (imul_py (-1171713193/2500000000) (-4686724063/10000000000) pt221.2 hd22.1 (by norm_num)) (imul_nx (-4091639/625000000) (4091639/625000000) pt221.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1716654257/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-83126063/500000000) := imul_px (-1716654257/10000000000) (-83126063/500000000) hp22 hc22 (by norm_num)
  have hi22 : (-229976689/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-436596369/5000000000) := imul_px (-229976689/2500000000) (-436596369/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-3023282369/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-23067120643/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (27113949491/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (14051714337/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3852653/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3868307/1048576) := imul_nn (3852653/1048576) (3868307/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (1885/512) (7827/1048576) (by norm_num) hx23
  have hc23 : (-172304409/200000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-8538220941/10000000000) := cos_encl2 _ (1885/512) (isub (-172304409/200000000) (-8538220941/10000000000) (imul_py (-4288420083/5000000000) (-343064049/400000000) pt222.1 hd23.1 (by norm_num)) (imul_nx (-9595071/2500000000) (9595071/2500000000) pt222.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-650724051/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5077607079/10000000000) := sin_encl2 _ (1885/512) (iadd (-650724051/1250000000) (-5077607079/10000000000) (imul_py (-2570885683/5000000000) (-5141628121/10000000000) pt222.2 hd23.1 (by norm_num)) (imul_nx (-32010521/5000000000) (32010521/5000000000) pt222.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-407182289/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1575109213/10000000000) := imul_px (-407182289/2500000000) (-1575109213/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-196833637/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-468351999/5000000000) := imul_px (-196833637/2000000000) (-468351999/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-6453747027/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-770069683/312500000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (13064890653/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (6791681169/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (488149/131072) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (490155/131072) := imul_nn (488149/131072) (490155/131072) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7643/2048) (1003/131072) (by norm_num) hx24
  have hc24 : (-1670021089/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-413233511/500000000) := cos_encl2 _ (7643/2048) (isub (-1670021089/2000000000) (-413233511/500000000) (imul_py (-166150189/200000000) (-1661453243/2000000000) pt223.1 hd24.1 (by norm_num)) (imul_nx (-8519199/2000000000) (8519199/2000000000) pt223.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-703751791/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2751354263/5000000000) := sin_encl2 _ (7643/2048) (iadd (-703751791/1250000000) (-2751354263/5000000000) (imul_py (-5566442917/10000000000) (-5566279937/10000000000) pt223.2 hd24.1 (by norm_num)) (imul_nx (-63571411/10000000000) (63571411/10000000000) pt223.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1543316727/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1490064353/10000000000) := imul_px (-1543316727/10000000000) (-1490064353/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1040573121/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-99210127/1000000000) := imul_px (-1040573121/10000000000) (-99210127/1000000000) hp24 hs24 (by norm_num)
  have hS24 : (-5471660967/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-26132294209/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (5017841637/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (13087311703/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (1977677/524288) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (1985715/524288) := imul_nn (1977677/524288) (1985715/524288) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7741/2048) (4019/524288) (by norm_num) hx25
  have hc25 : (-8077406371/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7985835173/10000000000) := cos_encl2 _ (7741/2048) (isub (-8077406371/10000000000) (-7985835173/10000000000) (imul_py (-8031738763/10000000000) (-8031502781/10000000000) pt224.1 hd25.1 (by norm_num)) (imul_nx (-5708451/1250000000) (5708451/1250000000) pt224.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-3009507589/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5895703399/10000000000) := sin_encl2 _ (7741/2048) (iadd (-3009507589/5000000000) (-5895703399/10000000000) (imul_py (-5957446807/10000000000) (-595727177/1000000000) pt224.2 hd25.1 (by norm_num)) (imul_nx (-61568371/10000000000) (61568371/10000000000) pt224.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-730443641/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-704227403/5000000000) := imul_px (-730443641/5000000000) (-704227403/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1088604723/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-519910041/5000000000) := imul_px (-1088604723/10000000000) (-519910041/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-28819192117/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-5508149803/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (12000301731/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (6283700831/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2971773/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (1000869/262144) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (1004891/262144) := imul_nn (1000869/262144) (1004891/262144) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7835/2048) (2011/262144) (by norm_num) hx26
  have hc26 : (-3899209611/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-770123003/1000000000) := cos_encl2 _ (7835/2048) (isub (-3899209611/5000000000) (-770123003/1000000000) (imul_py (-7749938647/10000000000) (-1549942121/2000000000) pt225.1 hd26.1 (by norm_num)) (imul_nx (-1939223/400000000) (1939223/400000000) pt225.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-637914011/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6260049073/10000000000) := sin_encl2 _ (7835/2048) (iadd (-637914011/1000000000) (-6260049073/10000000000) (imul_py (-631968757/1000000000) (-6319501613/10000000000) pt225.2 hd26.1 (by norm_num)) (imul_nx (-2972627/500000000) (2972627/500000000) pt225.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-345336373/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1329843967/10000000000) := imul_px (-345336373/2500000000) (-1329843967/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1129946491/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1080981669/10000000000) := imul_px (-1129946491/10000000000) (-1080981669/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-30200537609/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-14435296491/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (22870656971/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (4810764331/2000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (182049/1048576) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (1012481/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1016575/262144) := imul_nn (1012481/262144) (1016575/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (3963/1024) (2047/262144) (by norm_num) hx27
  have hc27 : (-469597699/625000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-463085001/625000000) := cos_encl2 _ (3963/1024) (isub (-469597699/625000000) (-463085001/625000000) (imul_py (-466348459/625000000) (-466334241/625000000) pt226.1 hd27.1 (by norm_num)) (imul_nx (-81231/15625000) (81231/15625000) pt226.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3357979697/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3299613113/5000000000) := sin_encl2 _ (3963/1024) (iadd (-3357979697/5000000000) (-3299613113/5000000000) (imul_py (-66576943/100000000) (-166437283/250000000) pt226.2 hd27.1 (by norm_num)) (imul_nx (-29132547/5000000000) (29132547/5000000000) pt226.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-163058837/1250000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-313419357/2500000000) := imul_px (-163058837/1250000000) (-313419357/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (-1165994351/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1116601291/10000000000) := imul_px (-1165994351/10000000000) (-1116601291/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-6301001661/2000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-3012427041/1000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1085233131/500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (5734305091/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (357131/2097152) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (255895/65536) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (256937/65536) := imul_nn (255895/65536) (256937/65536) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8013/2048) (521/65536) (by norm_num) hx28
  have hc28 : (-1806876447/2500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7116481363/10000000000) := cos_encl2 _ (8013/2048) (isub (-1806876447/2500000000) (-7116481363/10000000000) (imul_py (-1434421379/2000000000) (-112060629/156250000) pt227.1 hd28.1 (by norm_num)) (imul_nx (-55398893/10000000000) (55398893/10000000000) pt227.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1756395229/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6911326659/10000000000) := sin_encl2 _ (8013/2048) (iadd (-1756395229/2500000000) (-6911326659/10000000000) (imul_py (-6968563891/10000000000) (-1742085921/2500000000) pt227.2 hd28.1 (by norm_num)) (imul_nx (-2280681/400000000) (2280681/400000000) pt227.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1230796037/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-236149103/2000000000) := imul_px (-1230796037/10000000000) (-236149103/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (-598204789/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-573353427/5000000000) := imul_px (-598204789/5000000000) (-573353427/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-16367902171/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-1252200637/400000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (10254126521/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (2179051351/1000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (350535/2097152) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (4137733/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4154619/1048576) := imul_nn (4137733/1048576) (4154619/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4049/1024) (8443/1048576) (by norm_num) hx29
  have hc29 : (-3467624363/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3409055119/5000000000) := cos_encl2 _ (4049/1024) (isub (-3467624363/5000000000) (-3409055119/5000000000) (imul_py (-6876790943/10000000000) (-6876568021/10000000000) pt228.1 hd29.1 (by norm_num)) (imul_nx (-58457783/10000000000) (58457783/10000000000) pt228.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7315518861/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3602270713/5000000000) := sin_encl2 _ (4049/1024) (iadd (-7315518861/10000000000) (-3602270713/5000000000) (imul_py (-3630073909/5000000000) (-7259912469/10000000000) pt228.2 hd29.1 (by norm_num)) (imul_nx (-55371043/10000000000) (55371043/10000000000) pt228.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-57960687/500000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-555021449/5000000000) := imul_px (-57960687/500000000) (-555021449/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-152846897/1250000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1172956987/10000000000) := imul_px (-152846897/1250000000) (-1172956987/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-16947509041/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-32415058823/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (9642738933/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (20617556523/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (167625/1048576) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1377113/8388608) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4179187/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4196109/1048576) := imul_nn (4179187/1048576) (4196109/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8179/2048) (8461/1048576) (by norm_num) hx30
  have hc30 : (-1329014817/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3261699203/5000000000) := cos_encl2 _ (8179/2048) (isub (-1329014817/2000000000) (-3261699203/5000000000) (imul_py (-3292171711/5000000000) (-6584129069/10000000000) pt229.1 hd30.1 (by norm_num)) (imul_nx (-60730663/10000000000) (60730663/10000000000) pt229.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3789755517/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7473007373/10000000000) := sin_encl2 _ (8179/2048) (iadd (-3789755517/5000000000) (-7473007373/10000000000) (imul_py (-3763190857/5000000000) (-7526136693/10000000000) pt229.2 hd30.1 (by norm_num)) (imul_nx (-1328233/250000000) (1328233/250000000) pt229.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-136360793/1250000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1042828233/10000000000) := imul_px (-136360793/1250000000) (-1042828233/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-124428787/1000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1194632397/10000000000) := imul_px (-124428787/1000000000) (-1194632397/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-17492952213/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-2091117941/625000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (4510297499/2500000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (9711462063/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1317505/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (338333/2097152) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4219629/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4236563/1048576) := imul_nn (4219629/1048576) (4236563/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4129/1024) (8467/1048576) (by norm_num) hx31
  have hc31 : (-3175985981/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6226209153/10000000000) := cos_encl2 _ (4129/1024) (isub (-3175985981/5000000000) (-6226209153/10000000000) (imul_py (-251567723/400000000) (-157224701/250000000) pt230.1 hd31.1 (by norm_num)) (imul_nx (-62778887/10000000000) (62778887/10000000000) pt230.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-7825489541/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7723668621/10000000000) := sin_encl2 _ (4129/1024) (iadd (-7825489541/10000000000) (-7723668621/10000000000) (imul_py (-7774705813/10000000000) (-7774452349/10000000000) pt230.2 hd31.1 (by norm_num)) (imul_nx (-3173983/625000000) (3173983/625000000) pt230.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-40990481/400000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-244470289/2500000000) := imul_px (-40990481/400000000) (-244470289/2500000000) hp31 hc31 (by norm_num)
  have hi31 : (-631242121/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-242614079/2000000000) := imul_px (-631242121/5000000000) (-242614079/2000000000) hp31 hs31 (by norm_num)
  have hS31 : (-36010666451/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-8608942053/2500000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (8389352877/5000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (18209853731/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2590297/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2661395/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (1064571/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1068933/262144) := imul_nn (1064571/262144) (1068933/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (4167/1024) (2181/262144) (by norm_num) hx32
  have hc32 : (-606299607/1000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1185925227/2000000000) := cos_encl2 _ (4167/1024) (isub (-606299607/1000000000) (-1185925227/2000000000) (imul_py (-5996414871/10000000000) (-2998103667/5000000000) pt231.1 hd32.1 (by norm_num)) (imul_nx (-66581199/10000000000) (66581199/10000000000) pt231.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-4026288447/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3976260659/5000000000) := sin_encl2 _ (4167/1024) (iadd (-4026288447/5000000000) (-3976260659/5000000000) (imul_py (-8002687593/10000000000) (-8002410619/10000000000) pt231.2 hd32.1 (by norm_num)) (imul_nx (-49889301/10000000000) (49889301/10000000000) pt231.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-961782183/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-915497111/10000000000) := imul_px (-961782183/10000000000) (-915497111/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1277392381/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1227819449/10000000000) := imul_px (-1277392381/10000000000) (-1227819449/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-18486224317/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-35351265323/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (15501313373/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (8491017141/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (636921/4194304) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1309121/8388608) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (4296097/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4313695/1048576) := imul_nn (4296097/1048576) (4313695/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (1051/256) (8799/1048576) (by norm_num) hx33
  have hc33 : (-5772331709/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1408568973/2500000000) := cos_encl2 _ (1051/256) (isub (-5772331709/10000000000) (-1408568973/2500000000) (imul_py (-5703404203/10000000000) (-2851601699/5000000000) pt232.1 hd33.1 (by norm_num)) (imul_nx (-34463753/5000000000) (34463753/5000000000) pt232.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-8261943711/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8165935643/10000000000) := sin_encl2 _ (1051/256) (iadd (-8261943711/10000000000) (-8165935643/10000000000) (imul_py (-8214084277/10000000000) (-8213795077/10000000000) pt232.2 hd33.1 (by norm_num)) (imul_nx (-23929717/5000000000) (23929717/5000000000) pt232.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-900826533/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-855586203/10000000000) := imul_px (-900826533/10000000000) (-855586203/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-25787077/200000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-310007089/2500000000) := imul_px (-25787077/200000000) (-310007089/2500000000) hp33 hs33 (by norm_num)
  have hS33 : (-37873275167/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-18103425763/5000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (14211959523/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (7871002963/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2507013/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (1288523/8388608) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (4332995/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4350525/1048576) := imul_nn (4332995/1048576) (4350525/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (265/64) (8765/1048576) (by norm_num) hx34
  have hc34 : (-2740728751/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2670339779/5000000000) := cos_encl2 _ (265/64) (isub (-2740728751/5000000000) (-2670339779/5000000000) (imul_py (-5411163053/10000000000) (-5410974007/10000000000) pt233.1 hd34.1 (by norm_num)) (imul_nx (-70294449/10000000000) (70294449/10000000000) pt233.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-4227354663/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2090988047/2500000000) := sin_encl2 _ (265/64) (iadd (-4227354663/5000000000) (-2090988047/2500000000) (imul_py (-1681895531/2000000000) (-8409183859/10000000000) pt233.2 hd34.1 (by norm_num)) (imul_nx (-45231671/10000000000) (45231671/10000000000) pt233.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-841973313/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-798055713/10000000000) := imul_px (-841973313/10000000000) (-798055713/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1298676423/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1249822191/10000000000) := imul_px (-1298676423/10000000000) (-1249822191/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-241970303/62500000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-37004907239/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (129132831/100000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (2898436747/2000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2468143/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (39651/262144) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (4368811/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4386389/1048576) := imul_nn (4368811/1048576) (4386389/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4275/1024) (8789/1048576) (by norm_num) hx35
  have hc35 : (-5192620899/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1262112409/2500000000) := cos_encl2 _ (4275/1024) (isub (-5192620899/10000000000) (-1262112409/2500000000) (imul_py (-2560312603/5000000000) (-5120445329/10000000000) pt234.1 hd35.1 (by norm_num)) (imul_nx (-71995693/10000000000) (71995693/10000000000) pt234.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-345296083/400000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1709251957/2000000000) := sin_encl2 _ (4275/1024) (iadd (-345296083/400000000) (-1709251957/2000000000) (imul_py (-1717896359/2000000000) (-1717836013/2000000000) pt234.2 hd35.1 (by norm_num)) (imul_nx (-1073007/250000000) (1073007/250000000) pt234.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-392708991/5000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-371345747/5000000000) := imul_px (-392708991/5000000000) (-371345747/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-652853727/5000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1257264093/10000000000) := imul_px (-652853727/5000000000) (-1257264093/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-19750333231/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-37747598733/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (5803787823/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (6617459821/5000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2430945/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2499969/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (1100857/262144) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (1105351/262144) := imul_nn (1100857/262144) (1105351/262144) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4309/1024) (2247/262144) (by norm_num) hx36
  have hc36 : (-2453849969/5000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-14866993/31250000) := cos_encl2 _ (4309/1024) (isub (-2453849969/5000000000) (-14866993/31250000) (imul_py (-4832657617/10000000000) (-4832480081/10000000000) pt235.1 hd36.1 (by norm_num)) (imul_nx (-75042321/10000000000) (75042321/10000000000) pt235.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8796160753/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4356495839/5000000000) := sin_encl2 _ (4309/1024) (iadd (-8796160753/10000000000) (-4356495839/5000000000) (imul_py (-350189481/400000000) (-4377207703/5000000000) pt235.2 hd36.1 (by norm_num)) (imul_nx (-2588983/625000000) (2588983/625000000) pt235.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-731295211/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-689331861/10000000000) := imul_px (-731295211/10000000000) (-689331861/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-16383923/125000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1262474271/10000000000) := imul_px (-16383923/125000000) (-1262474271/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-40231961673/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-19218465297/5000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (5148430903/5000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (11972445371/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (299413/2097152) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (615961/4194304) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (4437095/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4455321/1048576) := imul_nn (4437095/1048576) (4455321/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (2171/512) (9113/1048576) (by norm_num) hx37
  have hc37 : (-4625461843/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4470490609/10000000000) := cos_encl2 _ (2171/512) (isub (-4625461843/10000000000) (-4470490609/10000000000) (imul_py (-2274031053/5000000000) (-2273945173/5000000000) pt236.1 hd37.1 (by norm_num)) (imul_nx (-77399737/10000000000) (77399737/10000000000) pt236.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-559089421/625000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4433020747/5000000000) := sin_encl2 _ (2171/512) (iadd (-559089421/625000000) (-4433020747/5000000000) (imul_py (-8905904283/10000000000) (-8905567947/10000000000) pt236.2 hd37.1 (by norm_num)) (imul_nx (-39526453/10000000000) (39526453/10000000000) pt236.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-84909919/1250000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-127651501/2000000000) := imul_px (-84909919/1250000000) (-127651501/2000000000) hp37 hc37 (by norm_num)
  have hi37 : (-164211883/1250000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1265815773/10000000000) := imul_px (-164211883/1250000000) (-1265815773/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-1636449641/400000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-39075188099/10000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (4491583371/5000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (5353314799/5000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (590279/4194304) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2429183/16777216) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (4469865/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4488087/1048576) := imul_nn (4469865/1048576) (4488087/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (2187/512) (9111/1048576) (by norm_num) hx38
  have hc38 : (-2173078519/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-837767309/2000000000) := cos_encl2 _ (2187/512) (isub (-2173078519/5000000000) (-837767309/2000000000) (imul_py (-213378867/500000000) (-4267416243/10000000000) pt237.1 hd38.1 (by norm_num)) (imul_nx (-39289849/5000000000) (39289849/5000000000) pt237.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-9080740527/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-1801247561/2000000000) := sin_encl2 _ (2187/512) (iadd (-9080740527/10000000000) (-1801247561/2000000000) (imul_py (-452182993/500000000) (-1130414809/1250000000) pt237.2 hd38.1 (by norm_num)) (imul_nx (-37080667/10000000000) (37080667/10000000000) pt237.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-629282641/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-294754773/5000000000) := imul_px (-629282641/10000000000) (-294754773/5000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1314805777/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-158434899/1250000000) := imul_px (-1314805777/10000000000) (-158434899/1250000000) hp38 hs38 (by norm_num)
  have hS38 : (-20770261833/5000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-7932939529/2000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (1533672193/2000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (4719575203/5000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2328285/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (598973/4194304) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (281353/65536) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (282487/65536) := imul_nn (281353/65536) (282487/65536) hT hL39 (by norm_num)
  have hd39 := dtrig _ (4405/1024) (567/65536) (by norm_num) hx39
  have hc39 : (-1017801531/2500000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-3912406589/10000000000) := cos_encl2 _ (4405/1024) (isub (-1017801531/2500000000) (-3912406589/10000000000) (imul_py (-1995940529/5000000000) (-798346331/2000000000) pt238.1 hd39.1 (by norm_num)) (imul_nx (-39662533/5000000000) (39662533/5000000000) pt238.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-9203227199/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4566905333/5000000000) := sin_encl2 _ (4405/1024) (iadd (-9203227199/10000000000) (-4566905333/5000000000) (imul_py (-2292172627/2500000000) (-9168347357/10000000000) pt238.2 hd39.1 (by norm_num)) (imul_nx (-34536691/10000000000) (34536691/10000000000) pt238.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-581393849/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-108590097/2000000000) := imul_px (-581393849/10000000000) (-108590097/2000000000) hp39 hc39 (by norm_num)
  have hi39 : (-1314278747/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-158444899/1250000000) := imul_px (-1314278747/10000000000) (-158444899/1250000000) hp39 hs39 (by norm_num)
  have hS39 : (-8424383503/2000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-4020764813/1000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (3177041109/5000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (4085795607/5000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (2296725/16777216) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2363883/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (4532877/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4551027/1048576) := imul_nn (4532877/1048576) (4551027/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8871/2048) (9075/1048576) (by norm_num) hx40
  have hc40 : (-949351237/2500000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-3636575797/10000000000) := cos_encl2 _ (8871/2048) (isub (-949351237/2500000000) (-3636575797/10000000000) (imul_py (-3717059977/10000000000) (-58076887/156250000) pt239.1 hd40.1 (by norm_num)) (imul_nx (-80344971/10000000000) (80344971/10000000000) pt239.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-186313493/200000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4625493839/5000000000) := sin_encl2 _ (8871/2048) (iadd (-186313493/200000000) (-4625493839/5000000000) (imul_py (-9283505003/10000000000) (-371326293/400000000) pt239.2 hd40.1 (by norm_num)) (imul_nx (-32169647/10000000000) (32169647/10000000000) pt239.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-535048307/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-497830781/10000000000) := imul_px (-535048307/10000000000) (-497830781/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-656281857/5000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-633209189/5000000000) := imul_px (-656281857/5000000000) (-633209189/5000000000) hp40 hs40 (by norm_num)
  have hS40 : (-21328482911/5000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-40705478911/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (630189813/1250000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (1726293209/2500000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (566589/4194304) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (583269/4194304) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (4562829/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4581491/1048576) := imul_nn (4562829/1048576) (4581491/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (4465/1024) (9331/1048576) (by norm_num) hx41
  have hc41 : (-22072749/62500000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-3364443421/10000000000) := cos_encl2 _ (4465/1024) (isub (-22072749/62500000) (-3364443421/10000000000) (imul_py (-3448109893/10000000000) (-430996671/1250000000) pt240.1 hd41.1 (by norm_num)) (imul_nx (-83529947/10000000000) (83529947/10000000000) pt240.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9417405193/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-4677832951/5000000000) := sin_encl2 _ (4465/1024) (iadd (-9417405193/10000000000) (-4677832951/5000000000) (imul_py (-293335043/312500000) (-9386349719/10000000000) pt240.2 hd41.1 (by norm_num)) (imul_nx (-30683817/10000000000) (30683817/10000000000) pt240.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-491117487/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-454486997/10000000000) := imul_px (-491117487/10000000000) (-454486997/10000000000) hp41 hc41 (by norm_num)
  have hi41 : (-1309604767/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-1263813349/10000000000) := imul_px (-1309604767/10000000000) (-1263813349/10000000000) hp41 hs41 (by norm_num)
  have hS41 : (-43148083309/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-10289991477/2500000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (3731913737/10000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (5641359487/10000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (1118553/8388608) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2303399/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (1148123/262144) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (1152805/262144) := imul_nn (1148123/262144) (1152805/262144) hT hL42 (by norm_num)
  have hd42 := dtrig _ (2247/512) (2341/262144) (by norm_num) hx42
  have hc42 : (-12756217/39062500) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-3096137359/10000000000) := cos_encl2 _ (2247/512) (isub (-12756217/39062500) (-3096137359/10000000000) (imul_py (-25447423/80000000) (-795200259/2500000000) pt241.1 hd42.1 (by norm_num)) (imul_nx (-84663677/10000000000) (84663677/10000000000) pt241.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9509002203/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-9451811483/10000000000) := sin_encl2 _ (2247/512) (iadd (-9509002203/10000000000) (-9451811483/10000000000) (imul_py (-474029793/500000000) (-4740108913/5000000000) pt241.2 hd42.1 (by norm_num)) (imul_nx (-28406343/10000000000) (28406343/10000000000) pt241.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-448343773/10000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-6450701/156250000) := imul_px (-448343773/10000000000) (-6450701/156250000) hp42 hc42 (by norm_num)
  have hi42 : (-261104419/2000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1260322581/10000000000) := imul_px (-261104419/2000000000) (-1260322581/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-21798213541/5000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-10393202693/2500000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (1213195821/5000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (2190518453/5000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (2208909/16777216) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (71087/524288) := rpow_mid 43 (by norm_num) rp165 rp166 h1 h2
  have hx43 : (2310881/524288) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (2320159/524288) := imul_nn (2310881/524288) (2320159/524288) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9045/2048) (4639/524288) (by norm_num) hx43
  have hc43 : (-3000502643/10000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-2831114753/10000000000) := cos_encl2 _ (9045/2048) (isub (-3000502643/10000000000) (-2831114753/10000000000) (imul_py (-291586577/1000000000) (-1457875813/5000000000) pt242.1 hd43.1 (by norm_num)) (imul_nx (-84636873/10000000000) (84636873/10000000000) pt242.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-9591244549/10000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-4769634917/5000000000) := sin_encl2 _ (9045/2048) (iadd (-9591244549/10000000000) (-4769634917/5000000000) (imul_py (-9565444413/10000000000) (-956506997/1000000000) pt242.2 hd43.1 (by norm_num)) (imul_nx (-3225017/1250000000) (3225017/1250000000) pt242.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-406831229/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-93187017/2500000000) := imul_px (-406831229/10000000000) (-93187017/2500000000) hp43 hc43 (by norm_num)
  have hi43 : (-260090943/2000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-1255952059/10000000000) := imul_px (-260090943/2000000000) (-1255952059/10000000000) hp43 hs43 (by norm_num)
  have hS43 : (-44003258311/10000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-1048638971/250000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (1125936927/10000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (3125084847/10000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have e1 := imul_nx (19334281027/10000000000) (10313263667/5000000000) hM hS43 (by norm_num)
  have e2 := imul_nn (164932167/1250000000) (3676857641/10000000000) hT hI43 (by norm_num)
  have e3 := icmul (-17493742847/10000000000) (-4007041731/2500000000) (((43:ℕ)):ℝ) (by positivity) hr43 (by norm_num)
  have hPR : (789998879/2500000000) ≤ PRe 43 σ t ∧ PRe 43 σ t ≤ (8275218051/10000000000) := iadd (789998879/2500000000) (8275218051/10000000000) (iadd (20653738363/10000000000) (972135399/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-51772583607/10000000000) (-9830990353/2000000000) hT hS43 (by norm_num)
  have f2 := imul_py (-1464883523/10000000000) (-64873319/1250000000) hM hI43 (by norm_num)
  have f3 := icmul (-11183910549/2000000000) (-54005938537/10000000000) (((43:ℕ)):ℝ) (by positivity) hi43 (by norm_num)
  have hPI : (1376170741/5000000000) ≤ PIm 43 σ t ∧ PIm 43 σ t ≤ (8229484503/10000000000) := isub (1376170741/5000000000) (8229484503/10000000000) (isub (-10250719411/2000000000) (-23845034121/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (789998879/2500000000)^2 ≤ PRe 43 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1376170741/5000000000)^2 ≤ PIm 43 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 43 σ t (17/32) (69/128) (753/640) (71087/524288) (789998879/2500000000) (1376170741/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp43.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (753/640) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨44, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (753/640) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (427573/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429515/524288) := imul_nn (427573/524288) (429515/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (837/1024) (971/524288) (by norm_num) hx2
  have hc2 : (6827804443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6854832111/10000000000) := cos_encl2 _ (837/1024) (isub (6827804443/10000000000) (6854832111/10000000000) (imul_nn (684131241/1000000000) (427582759/625000000) pt243.1 hd2.1 (by norm_num)) (imul_px (-13507967/10000000000) (13507967/10000000000) pt243.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7280895383/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1461249729/2000000000) := sin_encl2 _ (837/1024) (iadd (7280895383/10000000000) (1461249729/2000000000) (imul_nn (7293565759/10000000000) (7293578269/10000000000) pt243.2 hd2.1 (by norm_num)) (imul_px (-1583797/1250000000) (1583797/1250000000) pt243.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (117475417/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (37056531/78125000) := imul_nn (117475417/250000000) (37056531/78125000) hp2 hc2 (by norm_num)
  have hi2 : (2505420969/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (157987373/312500000) := imul_nn (2505420969/5000000000) (157987373/312500000) hp2 hs2 (by norm_num)
  have hS2 : (367475417/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (115181531/78125000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2505420969/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (157987373/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1354873/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1360775/1048576) := imul_nn (1354873/1048576) (1360775/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (663/512) (2951/1048576) (by norm_num) hx3
  have hc3 : (539358943/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2750963047/10000000000) := cos_encl2 _ (663/512) (isub (539358943/2000000000) (2750963047/10000000000) (imul_nn (2723873487/10000000000) (108955371/400000000) pt244.1 hd3.1 (by norm_num)) (imul_px (-6769693/2500000000) (6769693/2500000000) pt244.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2403542459/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9629539559/10000000000) := sin_encl2 _ (663/512) (iadd (2403542459/2500000000) (9629539559/10000000000) (imul_nn (1924367129/2000000000) (7697499/8000000) pt244.2 hd3.1 (by norm_num)) (imul_px (-7665809/10000000000) (7665809/10000000000) pt244.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (745795189/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1534667213/10000000000) := imul_nn (745795189/5000000000) (1534667213/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5317573171/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1342996833/2500000000) := imul_nn (5317573171/10000000000) (1342996833/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (8095303529/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16277903181/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10328415109/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2606895817/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1710221/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1710221/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3347/2048) (3443/1048576) (by norm_num) hx4
  have hc4 : (-333576381/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-601611601/10000000000) := cos_encl2 _ (3347/2048) (isub (-333576381/5000000000) (-601611601/10000000000) (imul_py (-158595973/2500000000) (-634380471/10000000000) pt245.1 hd4.1 (by norm_num)) (imul_px (-3276887/1000000000) (3276887/1000000000) pt245.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720769/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9981940569/10000000000) := sin_encl2 _ (3347/2048) (iadd (9977720769/10000000000) (9981940569/10000000000) (imul_nn (9979803769/10000000000) (9979857569/10000000000) pt245.2 hd4.1 (by norm_num)) (imul_nx (-2083/10000000) (2083/10000000) pt245.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-63886787/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-71237407/2500000000) := imul_px (-63886787/2000000000) (-71237407/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4725885973/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2389685491/5000000000) := imul_nn (4725885973/10000000000) (2389685491/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (15871173123/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15992953553/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7527150541/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (60827817/40000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (496397/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (498419/262144) := imul_nn (496397/262144) (498419/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1943/1024) (1011/262144) (by norm_num) hx5
  have hc5 : (-324538523/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3172307151/10000000000) := cos_encl2 _ (1943/1024) (isub (-324538523/1000000000) (-3172307151/10000000000) (imul_py (-3208858123/10000000000) (-1604417129/5000000000) pt246.1 hd5.1 (by norm_num)) (imul_px (-36527107/10000000000) (36527107/10000000000) pt246.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (472936649/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4741777181/5000000000) := sin_encl2 _ (1943/1024) (iadd (472936649/500000000) (4741777181/5000000000) (imul_nn (2367777113/2500000000) (947117889/1000000000) pt246.2 hd5.1 (by norm_num)) (imul_nx (-773467/625000000) (773467/625000000) pt246.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-172523629/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-66612629/500000000) := imul_px (-172523629/1250000000) (-66612629/500000000) hp5 hc5 (by norm_num)
  have hi5 : (1986160359/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (252071341/625000000) := imul_nn (1986160359/5000000000) (252071341/625000000) hp5 hs5 (by norm_num)
  have hS5 : (14490984091/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14660700973/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (95133109/50000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9620047853/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (34539/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34539/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2163/1024) (69/16384) (by norm_num) hx6
  have hc6 : (-1297595117/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-511815663/1000000000) := cos_encl2 _ (2163/1024) (isub (-1297595117/2500000000) (-511815663/1000000000) (imul_py (-1288572851/2500000000) (-2577122847/5000000000) pt247.1 hd6.1 (by norm_num)) (imul_px (-4511133/1250000000) (4511133/1250000000) pt247.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2136884781/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8591028951/10000000000) := sin_encl2 _ (2163/1024) (iadd (2136884781/2500000000) (8591028951/10000000000) (imul_nn (214231151/250000000) (1713864407/2000000000) pt247.2 hd6.1 (by norm_num)) (imul_nx (-5426729/2500000000) (5426729/2500000000) pt247.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2003579247/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-77929379/400000000) := imul_px (-2003579247/10000000000) (-77929379/400000000) hp6 hc6 (by norm_num)
  have hi6 : (650726877/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3316290091/10000000000) := imul_nn (650726877/2000000000) (3316290091/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3121851211/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6356233249/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4456051237/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22556385797/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (300061/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (301283/131072) := imul_nn (300061/131072) (301283/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2349/1024) (611/131072) (by norm_num) hx7
  have hc7 : (-6652437153/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-822808429/1250000000) := cos_encl2 _ (2349/1024) (isub (-6652437153/10000000000) (-822808429/1250000000) (imul_py (-6617488243/10000000000) (-3308708171/5000000000) pt248.1 hd7.1 (by norm_num)) (imul_px (-3494891/1000000000) (3494891/1000000000) pt248.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7466326843/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7528103941/10000000000) := sin_encl2 _ (2349/1024) (iadd (7466326843/10000000000) (7528103941/10000000000) (imul_nn (3748587331/5000000000) (3748628061/5000000000) pt248.2 hd7.1 (by norm_num)) (imul_nx (-30847819/10000000000) (30847819/10000000000) pt248.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-36969419/156250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-115291647/500000000) := imul_px (-36969419/156250000) (-115291647/500000000) hp7 hc7 (by norm_num)
  have hi7 : (2615448167/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2677487339/10000000000) := imul_nn (2615448167/10000000000) (2677487339/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2530340507/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5203316779/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (777990761/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1577117071/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1282719/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1288033/524288) := imul_nn (1282719/524288) (1288033/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5021/2048) (2657/524288) (by norm_num) hx8
  have hc8 : (-7745145767/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7680534811/10000000000) := cos_encl2 _ (5021/2048) (isub (-7745145767/10000000000) (-7680534811/10000000000) (imul_py (-1928222453/2500000000) (-3856395383/5000000000) pt249.1 hd8.1 (by norm_num)) (imul_px (-6451191/2000000000) (6451191/2000000000) pt249.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6325681883/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (800492347/1250000000) := sin_encl2 _ (5021/2048) (iadd (6325681883/10000000000) (800492347/1250000000) (imul_nn (3182384731/5000000000) (6364851197/10000000000) pt249.2 hd8.1 (by norm_num)) (imul_nx (-39087579/10000000000) (39087579/10000000000) pt249.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2566038967/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-125181263/500000000) := imul_px (-2566038967/10000000000) (-125181263/500000000) hp8 hc8 (by norm_num)
  have hi8 : (16109247/78125000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (132605287/625000000) := imul_nn (16109247/78125000) (132605287/625000000) hp8 hs8 (by norm_num)
  have hS8 : (7555323061/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3951504149/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (842427749/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (854861179/312500000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2710749/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2721571/1048576) := imul_nn (2710749/1048576) (2721571/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5305/2048) (5411/1048576) (by norm_num) hx9
  have hc9 : (-854567717/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8491508081/10000000000) := cos_encl2 _ (5305/2048) (isub (-854567717/1000000000) (-8491508081/10000000000) (imul_py (-8518649337/10000000000) (-4259267957/5000000000) pt250.1 hd9.1 (by norm_num)) (imul_px (-27027833/10000000000) (27027833/10000000000) pt250.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5193586453/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1056314861/2000000000) := sin_encl2 _ (5305/2048) (iadd (5193586453/10000000000) (1056314861/2000000000) (imul_nn (523754551/1000000000) (327350953/625000000) pt250.2 hd9.1 (by norm_num)) (imul_nx (-43959057/10000000000) (43959057/10000000000) pt250.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-166220787/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1298847937/5000000000) := imul_px (-166220787/625000000) (-1298847937/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (317761179/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (410924691/2500000000) := imul_nn (317761179/2000000000) (410924691/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (4895790469/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (663164053/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28546493863/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7249814123/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (710091/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (713013/262144) := imul_nn (710091/262144) (713013/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5559/2048) (1461/262144) (by norm_num) hx10
  have hc10 : (-4562116729/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2269476379/2500000000) := cos_encl2 _ (5559/2048) (isub (-4562116729/5000000000) (-2269476379/2500000000) (imul_py (-9101140161/10000000000) (-9100998813/10000000000) pt251.1 hd10.1 (by norm_num)) (imul_px (-23093297/10000000000) (23093297/10000000000) pt251.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1023197903/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (26214389/62500000) := sin_encl2 _ (5559/2048) (iadd (1023197903/2500000000) (26214389/62500000) (imul_nn (4143514749/10000000000) (4143579103/10000000000) pt251.2 hd10.1 (by norm_num)) (imul_nx (-50723137/10000000000) (50723137/10000000000) pt251.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2685014093/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2623753083/10000000000) := imul_px (-2685014093/10000000000) (-2623753083/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (591462127/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1234269233/10000000000) := imul_nn (591462127/5000000000) (1234269233/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (276347047/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2681559341/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (29729418117/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1209341029/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1478915/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1485053/524288) := imul_nn (1478915/524288) (1485053/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5789/2048) (3069/524288) (by norm_num) hx11
  have hc11 : (-9526304727/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-296558693/312500000) := cos_encl2 _ (5789/2048) (isub (-9526304727/10000000000) (-296558693/312500000) (imul_py (-4754086451/5000000000) (-9508010001/10000000000) pt252.1 hd11.1 (by norm_num)) (imul_px (-725273/400000000) (725273/400000000) pt252.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1520906139/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1576590219/5000000000) := sin_encl2 _ (5789/2048) (iadd (1520906139/5000000000) (1576590219/5000000000) (imul_nn (3097469823/10000000000) (3097522893/10000000000) pt252.2 hd11.1 (by norm_num)) (imul_nx (-11131509/2000000000) (11131509/2000000000) pt252.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-666231007/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2605461521/10000000000) := imul_px (-666231007/2500000000) (-2605461521/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (835134519/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (882082461/10000000000) := imul_nn (835134519/10000000000) (882082461/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-113536913/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3804891/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (7641138159/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15557804093/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3065667/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3078333/1048576) := imul_nn (3065667/1048576) (3078333/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (375/128) (6333/1048576) (by norm_num) hx12
  have hc12 : (-4894511309/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1952687783/2000000000) := cos_encl2 _ (375/128) (isub (-4894511309/5000000000) (-1952687783/2000000000) (imul_py (-122203999/125000000) (-9776141613/10000000000) pt253.1 hd12.1 (by norm_num)) (imul_px (-6351349/5000000000) (6351349/5000000000) pt253.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2044144583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (270284181/1250000000) := sin_encl2 _ (375/128) (iadd (2044144583/10000000000) (270284181/1250000000) (imul_nn (420637967/2000000000) (525807049/2500000000) pt253.2 hd12.1 (by norm_num)) (imul_nx (-14761313/2500000000) (14761313/2500000000) pt253.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1307357989/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2557740153/10000000000) := imul_px (-1307357989/5000000000) (-2557740153/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (535507081/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (577558267/10000000000) := imul_nn (535507081/10000000000) (577558267/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-306886363/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2481642333/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31100059717/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (31693166453/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3164417/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3177215/1048576) := imul_nn (3164417/1048576) (3177215/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6193/2048) (6399/1048576) (by norm_num) hx13
  have hc13 : (-9938016509/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9923503317/10000000000) := cos_encl2 _ (6193/2048) (isub (-9938016509/10000000000) (-9923503317/10000000000) (imul_py (-9930852373/10000000000) (-9930667453/10000000000) pt254.1 hd13.1 (by norm_num)) (imul_px (-895517/1250000000) (895517/1250000000) pt254.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (13916623/125000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (246911797/2000000000) := sin_encl2 _ (6193/2048) (iadd (13916623/125000000) (246911797/2000000000) (imul_nn (586966741/5000000000) (1173955343/10000000000) pt254.2 hd13.1 (by norm_num)) (imul_nx (-30301821/5000000000) (30301821/5000000000) pt254.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2544002919/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-622471783/2500000000) := imul_px (-2544002919/10000000000) (-622471783/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (34917931/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (316031037/10000000000) := imul_nn (34917931/1250000000) (316031037/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5612866549/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-994305893/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6275880633/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3200919749/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3255845/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3269083/1048576) := imul_nn (3255845/1048576) (3269083/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1593/512) (6619/1048576) (by norm_num) hx14
  have hc14 : (-249933269/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249163923/1250000000) := cos_encl2 _ (1593/512) (isub (-249933269/250000000) (-1249163923/1250000000) (imul_py (-4997710321/5000000000) (-4997610751/5000000000) pt255.1 hd14.1 (by norm_num)) (imul_px (-955059/5000000000) (955059/5000000000) pt255.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (239498261/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (73138777/2000000000) := sin_encl2 _ (1593/512) (iadd (239498261/10000000000) (73138777/2000000000) (imul_nn (151296529/5000000000) (18912443/625000000) pt255.2 hd14.1 (by norm_num)) (imul_nx (-63094797/10000000000) (63094797/10000000000) pt255.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2460389069/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-37643897/156250000) := imul_px (-2460389069/10000000000) (-37643897/156250000) hp14 hc14 (by norm_num)
  have hi14 : (11547753/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (89998947/10000000000) := imul_nn (11547753/2000000000) (89998947/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4036627809/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7380738873/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (3143714193/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32099196437/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1670319/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1677137/524288) := imul_nn (1670319/524288) (1677137/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3269/1024) (3409/524288) (by norm_num) hx15
  have hc15 : (-4995202803/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9983592419/10000000000) := cos_encl2 _ (3269/1024) (isub (-4995202803/5000000000) (-9983592419/10000000000) (imul_py (-2496776143/2500000000) (-9986893453/10000000000) pt256.1 hd15.1 (by norm_num)) (imul_nx (-1650517/5000000000) (1650517/5000000000) pt256.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-286310459/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-442734851/10000000000) := sin_encl2 _ (3269/1024) (iadd (-286310459/5000000000) (-442734851/10000000000) (imul_py (-507683251/10000000000) (-253836259/5000000000) pt256.2 hd15.1 (by norm_num)) (imul_nx (-64937667/10000000000) (64937667/10000000000) pt256.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-37034369/156250000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-72468611/312500000) := imul_px (-37034369/156250000) (-72468611/312500000) hp15 hc15 (by norm_num)
  have hi15 : (-135852931/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-25709687/2500000000) := imul_px (-135852931/10000000000) (-25709687/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-5221727617/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-387989377/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (31301288999/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (31996357689/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3420443/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3434213/1048576) := imul_nn (3420443/1048576) (3434213/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3347/1024) (6885/1048576) (by norm_num) hx16
  have hc16 : (-4963912713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-396439343/400000000) := cos_encl2 _ (3347/1024) (isub (-4963912713/5000000000) (-396439343/400000000) (imul_py (-1239938927/1250000000) (-1983859517/2000000000) pt257.1 hd16.1 (by norm_num)) (imul_nx (-831401/1000000000) (831401/1000000000) pt257.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-665672081/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-240210579/2000000000) := sin_encl2 _ (3347/1024) (iadd (-665672081/5000000000) (-240210579/2000000000) (imul_py (-1266212177/10000000000) (-15827311/125000000) pt257.2 hd16.1 (by norm_num)) (imul_nx (-13026397/2000000000) (13026397/2000000000) pt257.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-28449567/125000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-222341491/1000000000) := imul_px (-28449567/125000000) (-222341491/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (-19075761/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-269442371/10000000000) := imul_px (-19075761/625000000) (-269442371/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-6359710297/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2384629867/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (30996076823/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (15863457659/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (1747689/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1754903/524288) := imul_nn (1747689/524288) (1754903/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6841/2048) (3607/524288) (by norm_num) hx17
  have hc17 : (-9816745517/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9789347403/10000000000) := cos_encl2 _ (6841/2048) (isub (-9816745517/10000000000) (-9789347403/10000000000) (imul_py (-9803162461/10000000000) (-9802930459/10000000000) pt258.1 hd17.1 (by norm_num)) (imul_nx (-848941/625000000) (848941/625000000) pt258.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-2041780657/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1906846207/10000000000) := sin_encl2 _ (6841/2048) (iadd (-2041780657/10000000000) (-1906846207/10000000000) (imul_py (-394867359/2000000000) (-1974290069/10000000000) pt258.2 hd17.1 (by norm_num)) (imul_nx (-33721931/5000000000) (33721931/5000000000) pt258.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2179173593/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-531379177/2500000000) := imul_px (-2179173593/10000000000) (-531379177/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-226622687/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-414024889/10000000000) := imul_px (-226622687/5000000000) (-414024889/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-14898594187/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-14048666043/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (30542831449/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (31312890429/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3565895/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3580601/1048576) := imul_nn (3565895/1048576) (3580601/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6979/2048) (7353/1048576) (by norm_num) hx18
  have hc18 : (-9666421787/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4814650313/5000000000) := cos_encl2 _ (6979/2048) (isub (-9666421787/10000000000) (-4814650313/5000000000) (imul_py (-9647979813/10000000000) (-48238713/50000000) pt259.1 hd18.1 (by norm_num)) (imul_nx (-9220987/5000000000) (9220987/5000000000) pt259.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1348788191/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-640550341/2500000000) := sin_encl2 _ (6979/2048) (iadd (-1348788191/5000000000) (-640550341/2500000000) (imul_py (-657480301/2500000000) (-1314928271/5000000000) pt259.2 hd18.1 (by norm_num)) (imul_nx (-33827589/5000000000) (33827589/5000000000) pt259.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2081625061/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2027328241/10000000000) := imul_px (-2081625061/10000000000) (-2027328241/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-580912227/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-539439299/10000000000) := imul_px (-580912227/10000000000) (-539439299/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-1061263703/625000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-4018998571/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (14980959611/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3077345113/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (113517/32768) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (113971/32768) := imul_nn (113517/32768) (113971/32768) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7109/2048) (227/32768) (by norm_num) hx19
  have hc19 : (-9484144639/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9439074101/10000000000) := cos_encl2 _ (7109/2048) (isub (-9484144639/10000000000) (-9439074101/10000000000) (imul_py (-1182715361/1250000000) (-2365373963/2500000000) pt260.1 hd19.1 (by norm_num)) (imul_nx (-22421751/10000000000) (22421751/10000000000) pt260.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3302180047/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-792752599/2500000000) := sin_encl2 _ (7109/2048) (iadd (-3302180047/10000000000) (-792752599/2500000000) (imul_py (-1618317027/5000000000) (-3236556389/10000000000) pt260.2 hd19.1 (by norm_num)) (imul_nx (-65545993/10000000000) (65545993/10000000000) pt260.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-992271723/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-482548517/2500000000) := imul_px (-992271723/5000000000) (-482548517/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-690976363/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-324219589/5000000000) := imul_px (-690976363/10000000000) (-324219589/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-9482381347/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-281346693/156250000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (29270942859/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1882813247/625000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (461985/131072) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (463839/131072) := imul_nn (461985/131072) (463839/131072) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7233/2048) (927/131072) (by norm_num) hx20
  have hc20 : (-9275434999/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-461070369/500000000) := cos_encl2 _ (7233/2048) (isub (-9275434999/10000000000) (-461070369/500000000) (imul_py (-4624268421/5000000000) (-9248305537/10000000000) pt261.1 hd20.1 (by norm_num)) (imul_nx (-26898157/10000000000) (26898157/10000000000) pt261.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1934320419/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3737726113/10000000000) := sin_encl2 _ (7233/2048) (iadd (-1934320419/5000000000) (-3737726113/10000000000) (imul_py (-760646207/2000000000) (-950783979/2500000000) pt261.2 hd20.1 (by norm_num)) (imul_nx (-65409803/10000000000) (65409803/10000000000) pt261.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-9443487/50000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-917129077/5000000000) := imul_px (-9443487/50000000) (-917129077/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-787746547/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-148696491/2000000000) := imul_px (-787746547/10000000000) (-148696491/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-10426730047/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-9920223253/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (3560399539/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (29381529497/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3756073/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3771351/1048576) := imul_nn (3756073/1048576) (3771351/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7351/2048) (7639/1048576) (by norm_num) hx21
  have hc21 : (-9045720383/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8982399341/10000000000) := cos_encl2 _ (7351/2048) (isub (-9045720383/10000000000) (-8982399341/10000000000) (imul_py (-1802835893/2000000000) (-9013940259/10000000000) pt262.1 hd21.1 (by norm_num)) (imul_nx (-15770459/5000000000) (15770459/5000000000) pt262.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-439516917/1000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4263715553/10000000000) := sin_encl2 _ (7351/2048) (iadd (-439516917/1000000000) (-4263715553/10000000000) (imul_py (-4329499807/10000000000) (-1082346229/2500000000) pt262.2 hd21.1 (by norm_num)) (imul_nx (-65669363/10000000000) (65669363/10000000000) pt262.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-897396751/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-870168169/5000000000) := imul_px (-897396751/5000000000) (-870168169/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-436030561/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-826093211/10000000000) := imul_px (-436030561/5000000000) (-826093211/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-5662063399/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-5395195711/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (2761113519/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (14277718143/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (953363/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (957165/262144) := imul_nn (953363/262144) (957165/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7463/2048) (1901/262144) (by norm_num) hx22
  have hc22 : (-4399487187/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4364449441/5000000000) := cos_encl2 _ (7463/2048) (isub (-4399487187/5000000000) (-4364449441/5000000000) (imul_py (-8764051849/10000000000) (-8763821407/10000000000) pt263.1 hd22.1 (by norm_num)) (imul_nx (-1396901/400000000) (1396901/400000000) pt263.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1219824783/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-148501977/312500000) := sin_encl2 _ (7463/2048) (iadd (-1219824783/2500000000) (-148501977/312500000) (imul_py (-4815744511/10000000000) (-963123577/2000000000) pt263.2 hd22.1 (by norm_num)) (imul_nx (-63554621/10000000000) (63554621/10000000000) pt263.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1703218151/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1649336909/10000000000) := imul_px (-1703218151/10000000000) (-1649336909/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-944486311/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-179581719/2000000000) := imul_px (-944486311/10000000000) (-179581719/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-24351471747/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-23230119753/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (26666648879/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (27657527691/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3867961/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3883719/1048576) := imul_nn (3867961/1048576) (3883719/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3785/1024) (7879/1048576) (by norm_num) hx23
  have hc23 : (-4270089447/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-423039433/500000000) := cos_encl2 _ (3785/1024) (isub (-4270089447/5000000000) (-423039433/500000000) (imul_py (-2125150941/2500000000) (-850036379/1000000000) pt264.1 hd23.1 (by norm_num)) (imul_nx (-3957513/1000000000) (3957513/1000000000) pt264.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-213229043/400000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1300707579/2500000000) := sin_encl2 _ (3785/1024) (iadd (-213229043/400000000) (-1300707579/2500000000) (imul_py (-2633426269/5000000000) (-5266703853/10000000000) pt264.2 hd23.1 (by norm_num)) (imul_nx (-63873537/10000000000) (63873537/10000000000) pt264.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-40363559/250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1560824703/10000000000) := imul_px (-40363559/250000000) (-1560824703/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-100778721/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-959804861/10000000000) := imul_px (-100778721/1000000000) (-959804861/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-25966014107/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-3098868057/1250000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (25658861669/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (2669772283/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3920717/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3936435/1048576) := imul_nn (3920717/1048576) (3936435/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7673/2048) (7859/1048576) (by norm_num) hx24
  have hc24 : (-8267709037/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1022777841/1250000000) := cos_encl2 _ (7673/2048) (isub (-8267709037/10000000000) (-1022777841/1250000000) (imul_py (-514067587/625000000) (-8224850373/10000000000) pt265.1 hd24.1 (by norm_num)) (imul_nx (-8525529/2000000000) (8525529/2000000000) pt265.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-229967191/400000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2812863633/5000000000) := sin_encl2 _ (7673/2048) (iadd (-229967191/400000000) (-2812863633/5000000000) (imul_py (-2843766697/5000000000) (-5687373647/10000000000) pt265.2 hd24.1 (by norm_num)) (imul_nx (-61646381/10000000000) (61646381/10000000000) pt265.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1528087727/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-737599813/5000000000) := imul_px (-1528087727/10000000000) (-737599813/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-265649499/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1014280719/10000000000) := imul_px (-265649499/2500000000) (-1014280719/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-13747050917/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-13133072041/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (24596263673/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (25683442111/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (496397/131072) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (498419/131072) := imul_nn (496397/131072) (498419/131072) hT hL25 (by norm_num)
  have hd25 := dtrig _ (1943/512) (1011/131072) (by norm_num) hx25
  have hc25 : (-499220627/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7893525571/10000000000) := cos_encl2 _ (1943/512) (isub (-499220627/625000000) (-7893525571/10000000000) (imul_py (-794064591/1000000000) (-7940409693/10000000000) pt266.1 hd25.1 (by norm_num)) (imul_nx (-23442061/5000000000) (23442061/5000000000) pt266.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-613958259/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3008452159/5000000000) := sin_encl2 _ (1943/512) (iadd (-613958259/1000000000) (-3008452159/5000000000) (imul_py (-6078333863/10000000000) (-1215630609/2000000000) pt266.2 hd25.1 (by norm_num)) (imul_nx (-61248727/10000000000) (61248727/10000000000) pt266.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-361158041/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-696087121/5000000000) := imul_px (-361158041/2500000000) (-696087121/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (-555205329/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1061196183/10000000000) := imul_px (-555205329/5000000000) (-1061196183/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-14469366999/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-6914579581/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (4697170603/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (3077780741/1250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2971773/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (2009603/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (2017789/524288) := imul_nn (2009603/524288) (2017789/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3933/1024) (4093/524288) (by norm_num) hx26
  have hc26 : (-120369401/156250000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7602915413/10000000000) := cos_encl2 _ (3933/1024) (isub (-120369401/156250000) (-7602915413/10000000000) (imul_py (-153067903/200000000) (-7653161927/10000000000) pt267.1 hd26.1 (by norm_num)) (imul_nx (-25123257/5000000000) (25123257/5000000000) pt267.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6496016119/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-797040409/1250000000) := sin_encl2 _ (3933/1024) (iadd (-6496016119/10000000000) (-797040409/1250000000) (imul_py (-3218133881/5000000000) (-6436071629/10000000000) pt267.2 hd26.1 (by norm_num)) (imul_nx (-59748357/10000000000) (59748357/10000000000) pt267.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-341139351/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-82054191/625000000) := imul_px (-341139351/2500000000) (-82054191/625000000) hp26 hc26 (by norm_num)
  have hi26 : (-1150648911/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1101059831/10000000000) := imul_px (-1150648911/10000000000) (-1101059831/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-15151645701/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-1448559269/500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (2791900513/1250000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (23521186097/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (182049/1048576) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (1016411/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1020581/262144) := imul_nn (1016411/262144) (1020581/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7957/2048) (2085/262144) (by norm_num) hx27
  have hc27 : (-7413793907/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7305870823/10000000000) := cos_encl2 _ (7957/2048) (isub (-7413793907/10000000000) (-7305870823/10000000000) (imul_py (-1839987191/2500000000) (-3679857983/5000000000) pt268.1 hd27.1 (by norm_num)) (imul_nx (-53845143/10000000000) (53845143/10000000000) pt268.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3414204737/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3355559259/5000000000) := sin_encl2 _ (7957/2048) (iadd (-3414204737/5000000000) (-3355559259/5000000000) (imul_py (-6769871063/10000000000) (-6769656929/10000000000) pt268.2 hd27.1 (by norm_num)) (imul_nx (-58538411/10000000000) (58538411/10000000000) pt268.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-160893651/1250000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-247233373/2000000000) := imul_px (-160893651/1250000000) (-247233373/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1185517423/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-567766837/5000000000) := imul_px (-1185517423/10000000000) (-567766837/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (-3159044061/1000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-6041470449/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (21149686681/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (22385652423/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (357131/2097152) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (2055355/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2063685/524288) := imul_nn (2055355/524288) (2063685/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8045/2048) (4165/524288) (by norm_num) hx28
  have hc28 : (-1423718901/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7005886707/10000000000) := cos_encl2 _ (8045/2048) (isub (-1423718901/2000000000) (-7005886707/10000000000) (imul_py (-7062352031/10000000000) (-7062129181/10000000000) pt269.1 hd28.1 (by norm_num)) (imul_nx (-28121237/5000000000) (28121237/5000000000) pt269.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1427175389/2000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7023445383/10000000000) := sin_encl2 _ (8045/2048) (iadd (-1427175389/2000000000) (-7023445383/10000000000) (imul_py (-110621451/156250000) (-884943683/1250000000) pt269.2 hd28.1 (by norm_num)) (imul_nx (-56104081/10000000000) (56104081/10000000000) pt269.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-303062293/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1162395977/10000000000) := imul_px (-303062293/2500000000) (-1162395977/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-18987379/156250000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-58265463/500000000) := imul_px (-18987379/156250000) (-58265463/500000000) hp28 hs28 (by norm_num)
  have hS28 : (-16401344891/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-15684874111/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (797379777/400000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (21220343163/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (350535/2097152) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (1038571/262144) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1042709/262144) := imul_nn (1038571/262144) (1042709/262144) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4065/1024) (2069/262144) (by norm_num) hx29
  have hc29 : (-136413177/200000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6704163147/10000000000) := cos_encl2 _ (4065/1024) (isub (-136413177/200000000) (-6704163147/10000000000) (imul_py (-3381258157/5000000000) (-6762305683/10000000000) pt270.1 hd29.1 (by norm_num)) (imul_nx (-7267817/1250000000) (7267817/1250000000) pt270.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7420080969/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7313103729/10000000000) := sin_encl2 _ (4065/1024) (iadd (-7420080969/10000000000) (-7313103729/10000000000) (imul_py (-3683353537/5000000000) (-920809703/1250000000) pt270.2 hd29.1 (by norm_num)) (imul_nx (-10674779/2000000000) (10674779/2000000000) pt270.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-570030129/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-5457457/50000000) := imul_px (-570030129/5000000000) (-5457457/50000000) hp29 hc29 (by norm_num)
  have hi29 : (-248050507/2000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1190631799/10000000000) := imul_px (-248050507/2000000000) (-1190631799/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-848568751/250000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-16230619811/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (1869424189/1000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (5007427841/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (167625/1048576) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1377113/8388608) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (1049027/262144) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (1053245/262144) := imul_nn (1049027/262144) (1053245/262144) hT hL30 (by norm_num)
  have hd30 := dtrig _ (2053/512) (2109/262144) (by norm_num) hx30
  have hc30 : (-1630904023/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-3200306597/5000000000) := cos_encl2 _ (2053/512) (isub (-1630904023/2500000000) (-3200306597/5000000000) (imul_py (-6462219211/10000000000) (-258480403/400000000) pt271.1 hd30.1 (by norm_num)) (imul_nx (-61396881/10000000000) (61396881/10000000000) pt271.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-7683485279/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1515851731/2000000000) := sin_encl2 _ (2053/512) (iadd (-7683485279/10000000000) (-1515851731/2000000000) (imul_py (-1526299091/2000000000) (-7631248479/10000000000) pt271.2 hd30.1 (by norm_num)) (imul_nx (-812341/156250000) (812341/156250000) pt271.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-535473617/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1023199831/10000000000) := imul_px (-535473617/5000000000) (-1023199831/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1261356767/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1211617691/10000000000) := imul_px (-1261356767/10000000000) (-1211617691/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-17506848637/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-33484439453/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (17432885123/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (18818093673/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1317505/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (338333/2097152) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4236543/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4253441/1048576) := imul_nn (4236543/1048576) (4253441/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8291/2048) (8449/1048576) (by norm_num) hx31
  have hc31 : (-6226559847/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3049726077/5000000000) := cos_encl2 _ (8291/2048) (isub (-6226559847/10000000000) (-3049726077/5000000000) (imul_py (-1540776509/2500000000) (-1232581193/2000000000) pt272.1 hd31.1 (by norm_num)) (imul_nx (-63453811/10000000000) (63453811/10000000000) pt272.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-1981172873/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-782511623/1000000000) := sin_encl2 _ (8291/2048) (iadd (-1981172873/2500000000) (-782511623/1000000000) (imul_py (-7875031683/10000000000) (-7874776039/10000000000) pt272.2 hd31.1 (by norm_num)) (imul_nx (-49659809/10000000000) (49659809/10000000000) pt272.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1004529321/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-957972849/10000000000) := imul_px (-1004529321/10000000000) (-957972849/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-319622117/2500000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1229003639/10000000000) := imul_px (-319622117/2500000000) (-1229003639/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-7203645319/2000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-17221206151/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (3230879331/2000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (8794545017/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2590297/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2661395/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (4275731/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4293101/1048576) := imul_nn (4275731/1048576) (4293101/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (523/128) (8685/1048576) (by norm_num) hx32
  have hc32 : (-5929836451/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-2897718757/5000000000) := cos_encl2 _ (523/128) (isub (-5929836451/10000000000) (-2897718757/5000000000) (imul_py (-5862737533/10000000000) (-366408527/625000000) pt273.1 hd32.1 (by norm_num)) (imul_nx (-33549459/5000000000) (33549459/5000000000) pt273.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-1629937831/2000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8052293133/10000000000) := sin_encl2 _ (523/128) (iadd (-1629937831/2000000000) (-8052293133/10000000000) (imul_py (-2025282521/2500000000) (-2025213051/2500000000) pt273.2 hd32.1 (by norm_num)) (imul_nx (-48559071/10000000000) (48559071/10000000000) pt273.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-940658873/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-894779229/10000000000) := imul_px (-940658873/10000000000) (-894779229/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-258559489/2000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-155402949/1250000000) := imul_px (-258559489/2000000000) (-155402949/1250000000) hp32 hs32 (by norm_num)
  have hS32 : (-9239721367/2500000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-35337191531/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (1486159921/1000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (8172933221/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (636921/4194304) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1309121/8388608) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (2156847/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2165457/524288) := imul_nn (2156847/524288) (2165457/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (4221/1024) (4305/524288) (by norm_num) hx33
  have hc33 : (-1126894599/2000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5497855133/10000000000) := cos_encl2 _ (4221/1024) (isub (-1126894599/2000000000) (-5497855133/10000000000) (imul_py (-173945559/312500000) (-34787939/62500000) pt274.1 hd33.1 (by norm_num)) (imul_nx (-68215107/10000000000) (68215107/10000000000) pt274.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-4176669363/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8261648063/10000000000) := sin_encl2 _ (4221/1024) (iadd (-4176669363/5000000000) (-8261648063/10000000000) (imul_py (-4153816713/5000000000) (-8307353363/10000000000) pt274.2 hd33.1 (by norm_num)) (imul_nx (-457053/100000000) (457053/100000000) pt274.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-879312387/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-52179387/625000000) := imul_px (-879312387/10000000000) (-52179387/625000000) hp33 hc33 (by norm_num)
  have hi33 : (-1303616899/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1254562651/10000000000) := imul_px (-1303616899/10000000000) (-1254562651/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-7567639571/2000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-36172061723/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (13557982311/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (15091303791/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2507013/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (1288523/8388608) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (2175239/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2183929/524288) := imul_nn (2175239/524288) (2183929/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4257/1024) (4345/524288) (by norm_num) hx34
  have hc34 : (-1335310283/2500000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-5200204509/10000000000) := cos_encl2 _ (4257/1024) (isub (-1335310283/2500000000) (-5200204509/10000000000) (imul_py (-5270813323/10000000000) (-2635316159/5000000000) pt275.1 hd34.1 (by norm_num)) (imul_nx (-70427809/10000000000) (70427809/10000000000) pt275.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8541829937/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8454175111/10000000000) := sin_encl2 _ (4257/1024) (iadd (-8541829937/10000000000) (-8454175111/10000000000) (imul_py (-8498148441/10000000000) (-8497856607/10000000000) pt275.2 hd34.1 (by norm_num)) (imul_nx (-5460187/1250000000) (5460187/1250000000) pt275.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-82043553/1000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-38853229/500000000) := imul_px (-82043553/1000000000) (-38853229/500000000) hp34 hc34 (by norm_num)
  have hi34 : (-1312058489/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-157913021/1250000000) := imul_px (-1312058489/10000000000) (-157913021/1250000000) hp34 hs34 (by norm_num)
  have hS34 : (-7731726677/2000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-36949126303/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (6122961911/5000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (13827999623/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2468143/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (39651/262144) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (4386253/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4403763/1048576) := imul_nn (4386253/1048576) (4403763/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (1073/256) (8755/1048576) (by norm_num) hx35
  have hc35 : (-5049744353/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1226184189/2500000000) := cos_encl2 _ (1073/256) (isub (-5049744353/10000000000) (-1226184189/2500000000) (imul_py (-4977327301/10000000000) (-311072113/625000000) pt276.1 hd35.1 (by norm_num)) (imul_nx (-18104263/2500000000) (18104263/2500000000) pt276.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1742972481/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8631444503/10000000000) := sin_encl2 _ (1073/256) (iadd (-1742972481/2000000000) (-8631444503/10000000000) (imul_py (-1734660923/2000000000) (-8673002293/10000000000) pt276.2 hd35.1 (by norm_num)) (imul_nx (-4155779/1000000000) (4155779/1000000000) pt276.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-763806967/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-180387373/2500000000) := imul_px (-763806967/10000000000) (-180387373/2500000000) hp35 hc35 (by norm_num)
  have hi35 : (-32954503/250000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-634897927/5000000000) := imul_px (-32954503/250000000) (-634897927/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-1231951261/312500000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-7534135159/2000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (5463871851/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (12558203769/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2430945/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2499969/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (34539/8192) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (34677/8192) := imul_nn (34539/8192) (34677/8192) hT hL36 (by norm_num)
  have hd36 := dtrig _ (2163/512) (69/8192) (by norm_num) hx36
  have hc36 : (-4761061447/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4612084357/10000000000) := cos_encl2 _ (2163/512) (isub (-4761061447/10000000000) (-4612084357/10000000000) (imul_py (-2343328013/5000000000) (-2343244889/5000000000) pt277.1 hd36.1 (by norm_num)) (imul_nx (-74405421/10000000000) (74405421/10000000000) pt277.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8873231589/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-8793968217/10000000000) := sin_encl2 _ (2163/512) (iadd (-8873231589/10000000000) (-8793968217/10000000000) (imul_py (-441687829/500000000) (-4416721613/5000000000) pt277.2 hd36.1 (by norm_num)) (imul_nx (-39475009/10000000000) (39475009/10000000000) pt277.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-177361161/2500000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-668270791/10000000000) := imul_px (-177361161/2500000000) (-668270791/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1322198147/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1274207417/10000000000) := imul_px (-1322198147/10000000000) (-1274207417/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-10032971249/2500000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-19169473293/5000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (1921109111/2000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (176312443/156250000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (299413/2097152) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (615961/4194304) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (4454639/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4472593/1048576) := imul_nn (4454639/1048576) (4472593/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (4359/1024) (8977/1048576) (by norm_num) hx37
  have hc37 : (-17905883/40000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4322548489/10000000000) := cos_encl2 _ (4359/1024) (isub (-17905883/40000000) (-4322548489/10000000000) (imul_py (-879918047/2000000000) (-1099857251/2500000000) pt278.1 hd37.1 (by norm_num)) (imul_nx (-15376103/2000000000) (15376103/2000000000) pt278.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-4508921989/5000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-2235545979/2500000000) := sin_encl2 _ (4359/1024) (iadd (-4508921989/5000000000) (-2235545979/2500000000) (imul_py (-4490089247/5000000000) (-44899247/50000000) pt278.2 hd37.1 (by norm_num)) (imul_nx (-9416371/2500000000) (9416371/2500000000) pt278.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-131479807/2000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-987417/16000000) := imul_px (-131479807/2000000000) (-987417/16000000) hp37 hc37 (by norm_num)
  have hi37 : (-1324329423/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-638343361/5000000000) := imul_px (-1324329423/10000000000) (-638343361/5000000000) hp37 hs37 (by norm_num)
  have hS37 : (-40789284031/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-38956082211/10000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (2070304033/2500000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (1000730963/1000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (590279/4194304) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2429183/16777216) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (4487745/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4506047/1048576) := imul_nn (4487745/1048576) (4506047/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8783/2048) (9151/1048576) (by norm_num) hx38
  have hc38 : (-4191956559/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-4032700723/10000000000) := cos_encl2 _ (8783/2048) (isub (-4191956559/10000000000) (-4032700723/10000000000) (imul_py (-128512717/312500000) (-2056125169/5000000000) pt279.1 hd38.1 (by norm_num)) (imul_nx (-15909923/2000000000) (15909923/2000000000) pt279.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-9151157193/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-2269757879/2500000000) := sin_encl2 _ (8783/2048) (iadd (-9151157193/10000000000) (-2269757879/2500000000) (imul_py (-4557633957/5000000000) (-1822984159/2000000000) pt279.2 hd38.1 (by norm_num)) (imul_nx (-35889279/10000000000) (35889279/10000000000) pt279.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-606955863/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-70942001/1250000000) := imul_px (-606955863/10000000000) (-70942001/1250000000) hp38 hc38 (by norm_num)
  have hi38 : (-165625181/1250000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-159715463/1250000000) := imul_px (-165625181/1250000000) (-159715463/1250000000) hp38 hs38 (by norm_num)
  have hS38 : (-20698119947/5000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-39523618219/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (1739053671/2500000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (4364792963/5000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2328285/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (598973/4194304) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (4519481/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4537799/1048576) := imul_nn (4519481/1048576) (4537799/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8845/2048) (9159/1048576) (by norm_num) hx39
  have hc39 : (-15294079/39062500) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-750759607/2000000000) := cos_encl2 _ (8845/2048) (isub (-15294079/39062500) (-750759607/2000000000) (imul_py (-3834614271/10000000000) (-958616997/2500000000) pt280.1 hd39.1 (by norm_num)) (imul_nx (-80669953/10000000000) (80669953/10000000000) pt280.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-1853812629/2000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-9201722393/10000000000) := sin_encl2 _ (8845/2048) (iadd (-1853812629/2000000000) (-9201722393/10000000000) (imul_py (-9235568927/10000000000) (-9235216611/10000000000) pt280.2 hd39.1 (by norm_num)) (imul_nx (-16747109/5000000000) (16747109/5000000000) pt280.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-559127221/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-520939329/10000000000) := imul_px (-559127221/10000000000) (-520939329/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-264736107/2000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1276983751/10000000000) := imul_px (-264736107/2000000000) (-1276983751/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-8391073423/2000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-10011139387/2500000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (5632534149/10000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (298104087/400000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (2296725/16777216) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2363883/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (4550585/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4569159/1048576) := imul_nn (4550585/1048576) (4569159/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (4453/1024) (9287/1048576) (by norm_num) hx40
  have hc40 : (-182032187/500000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1737479613/5000000000) := cos_encl2 _ (4453/1024) (isub (-182032187/500000000) (-1737479613/5000000000) (imul_py (-444733907/1250000000) (-355773171/1000000000) pt281.1 hd40.1 (by norm_num)) (imul_nx (-20693121/2500000000) (20693121/2500000000) pt281.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-1875436299/2000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-372551697/400000000) := sin_encl2 _ (4453/1024) (iadd (-1875436299/2000000000) (-372551697/400000000) (imul_py (-1869134047/2000000000) (-1869060737/2000000000) pt281.2 hd40.1 (by norm_num)) (imul_nx (-1575563/500000000) (1575563/500000000) pt281.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-256480451/5000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-475706203/10000000000) := imul_px (-256480451/5000000000) (-475706203/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-1321229931/10000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1275016063/10000000000) := imul_px (-1321229931/10000000000) (-1275016063/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-42468328017/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-40520263751/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (2155652109/5000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (96524783/156250000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (566589/4194304) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (583269/4194304) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (71585/16384) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (71871/16384) := imul_nn (71585/16384) (71871/16384) hT hL41 (by norm_num)
  have hd41 := dtrig _ (4483/1024) (143/16384) (by norm_num) hx41
  have hc41 : (-3365028619/10000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1600007899/5000000000) := cos_encl2 _ (4483/1024) (isub (-3365028619/10000000000) (-1600007899/5000000000) (imul_py (-131303389/400000000) (-820614923/2500000000) pt282.1 hd41.1 (by norm_num)) (imul_nx (-41221947/5000000000) (41221947/5000000000) pt282.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-2368632471/2500000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-2354217279/2500000000) := sin_encl2 _ (4483/1024) (iadd (-2368632471/2500000000) (-2354217279/2500000000) (imul_py (-4722939697/5000000000) (-4722759803/5000000000) pt282.2 hd41.1 (by norm_num)) (imul_nx (-2865049/1000000000) (2865049/1000000000) pt282.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-46794817/1000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-86455047/2000000000) := imul_px (-46794817/1000000000) (-86455047/2000000000) hp41 hc41 (by norm_num)
  have hi41 : (-26350973/200000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-636040503/5000000000) := imul_px (-26350973/200000000) (-636040503/5000000000) hp41 hs41 (by norm_num)
  have hS41 : (-42936276187/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-20476269493/5000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (187109723/625000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (2452752553/5000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (1118553/8388608) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2303399/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (576373/131072) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (578699/131072) := imul_nn (576373/131072) (578699/131072) hT hL42 (by norm_num)
  have hd42 := dtrig _ (141/32) (1163/131072) (by norm_num) hx42
  have hc42 : (-619679647/2000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-292907099/1000000000) := cos_encl2 _ (141/32) (isub (-619679647/2000000000) (-292907099/1000000000) (imul_py (-753448483/2500000000) (-3013675293/10000000000) pt283.1 hd42.1 (by norm_num)) (imul_nx (-84604303/10000000000) (84604303/10000000000) pt283.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9561784411/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-9507926361/10000000000) := sin_encl2 _ (141/32) (iadd (-9561784411/10000000000) (-9507926361/10000000000) (imul_py (-476752153/500000000) (-148979183/156250000) pt283.2 hd42.1 (by norm_num)) (imul_nx (-26741351/10000000000) (26741351/10000000000) pt283.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-212694627/5000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-78113583/2000000000) := imul_px (-212694627/5000000000) (-78113583/2000000000) hp42 hc42 (by norm_num)
  have hi42 : (-1312768737/10000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-633902523/5000000000) := imul_px (-1312768737/10000000000) (-633902523/5000000000) hp42 hs42 (by norm_num)
  have hS42 : (-43361665441/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-41343106901/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (1680986831/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (181885003/500000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (2208909/16777216) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (71087/524288) := rpow_mid 43 (by norm_num) rp165 rp166 h1 h2
  have hx43 : (4640207/1048576) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (4658737/1048576) := imul_nn (4640207/1048576) (4658737/1048576) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9081/2048) (9265/1048576) (by norm_num) hx43
  have hc43 : (-2832239461/10000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-166388503/625000000) := cos_encl2 _ (9081/2048) (isub (-2832239461/10000000000) (-166388503/625000000) (imul_py (-85852543/312500000) (-2747174133/10000000000) pt284.1 hd43.1 (by norm_num)) (imul_nx (-16991617/2000000000) (16991617/2000000000) pt284.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-4819746929/5000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-4795284851/5000000000) := sin_encl2 _ (9081/2048) (iadd (-4819746929/5000000000) (-4795284851/5000000000) (imul_py (-9615219449/10000000000) (-9614844111/10000000000) pt284.2 hd43.1 (by norm_num)) (imul_nx (-24274409/10000000000) (24274409/10000000000) pt284.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-384016813/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-5476729/156250000) := imul_px (-384016813/10000000000) (-5476729/156250000) hp43 hc43 (by norm_num)
  have hi43 : (-1306996727/10000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-1262706263/10000000000) := imul_px (-1306996727/10000000000) (-1262706263/10000000000) hp43 hs43 (by norm_num)
  have hS43 : (-21872841127/5000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-41693617557/10000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (46748763/1250000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (2374993797/10000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2181703/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2247171/16777216) := rpow_mid 44 (by norm_num) rp286 rp287 h1 h2
  have hx44 : (1167153/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1171919/262144) := imul_nn (1167153/262144) (1171919/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (9137/2048) (2383/262144) (by norm_num) hx44
  have hc44 : (-2571427541/10000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-47904237/200000000) := cos_encl2 _ (9137/2048) (isub (-2571427541/10000000000) (-47904237/200000000) (imul_py (-2483371/10000000) (-2483268391/10000000000) pt285.1 hd44.1 (by norm_num)) (imul_nx (-88056541/10000000000) (88056541/10000000000) pt285.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-4854655813/5000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-9663761599/10000000000) := sin_encl2 _ (9137/2048) (iadd (-4854655813/5000000000) (-9663761599/10000000000) (imul_py (-9686736731/10000000000) (-4843168247/5000000000) pt285.2 hd44.1 (by norm_num)) (imul_nx (-4514979/2000000000) (4514979/2000000000) pt285.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-344421709/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-77868117/2500000000) := imul_px (-344421709/10000000000) (-77868117/2500000000) hp44 hc44 (by norm_num)
  have hi44 : (-16256037/125000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-251334401/2000000000) := imul_px (-16256037/125000000) (-251334401/2000000000) hp44 hs44 (by norm_num)
  have hS44 : (-44090103963/10000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-1680203601/400000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-115811607/1250000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (8736889/78125000) := SI_step 43 hI43 hi44 (by norm_num)
  have e1 := imul_nx (19361721183/10000000000) (20667236233/10000000000) hM hS44 (by norm_num)
  have e2 := imul_px (-1094419687/10000000000) (1321017617/10000000000) hT hI44 (by norm_num)
  have e3 := icmul (-3788638799/2500000000) (-856549287/625000000) (((44:ℕ)):ℝ) (by positivity) hr44 (by norm_num)
  have hPR : (31127463/100000000) ≤ PRe 44 σ t ∧ PRe 44 σ t ≤ (4141732629/5000000000) := iadd (31127463/100000000) (4141732629/5000000000) (iadd (2283412687/1250000000) (439765077/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-52081435307/10000000000) (-12355403433/2500000000) hT hS44 (by norm_num)
  have f2 := imul_nx (-26210667/500000000) (434293527/10000000000) hM hI44 (by norm_num)
  have f3 := icmul (-178816407/31250000) (-2764678411/500000000) (((44:ℕ)):ℝ) (by positivity) hi44 (by norm_num)
  have hPI : (1388919693/5000000000) ≤ PIm 44 σ t ∧ PIm 44 σ t ≤ (1040481231/1250000000) := isub (1388919693/5000000000) (1040481231/1250000000) (isub (-26257864417/5000000000) (-6112175049/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (31127463/100000000)^2 ≤ PRe 44 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1388919693/5000000000)^2 ≤ PIm 44 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 44 σ t (17/32) (69/128) (189/160) (2247171/16777216) (31127463/100000000) (1388919693/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp44.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (75/64) ≤ t) (h4 : t ≤ (753/640)) : ZC σ t := by
  refine ⟨21, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (75/64) ≤ t ∧ t ≤ (753/640) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp167 rp168 h1 h2
  have hx2 : (851739/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (855269/1048576) := imul_nn (851739/1048576) (855269/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1667/2048) (1765/1048576) (by norm_num) hx2
  have hc2 : (1713491563/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1719612683/2500000000) := cos_encl2 _ (1667/2048) (isub (1713491563/2500000000) (1719612683/2500000000) (imul_nn (1716550907/2500000000) (1716553339/2500000000) pt201.1 hd2.1 (by norm_num)) (imul_px (-191209/156250000) (191209/156250000) pt201.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3629292263/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7281709731/10000000000) := sin_encl2 _ (1667/2048) (iadd (3629292263/5000000000) (7281709731/10000000000) (imul_nn (3635070989/5000000000) (7270152279/10000000000) pt201.2 hd2.1 (by norm_num)) (imul_px (-2889363/2500000000) (2889363/2500000000) pt201.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4691547109/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (473387441/1000000000) := imul_nn (4691547109/10000000000) (473387441/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (4968508743/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2505702279/5000000000) := imul_nn (4968508743/10000000000) (2505702279/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14691547109/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1473387441/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4968508743/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2505702279/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp169 rp170 h1 h2
  have hx3 : (674987/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (677717/524288) := imul_nn (674987/524288) (677717/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1321/1024) (1365/524288) (by norm_num) hx3
  have hc3 : (2745808111/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2795849343/10000000000) := cos_encl2 _ (1321/1024) (isub (2745808111/10000000000) (2795849343/10000000000) (imul_nn (2770824031/10000000000) (2770833423/10000000000) pt202.1 hd3.1 (by norm_num)) (imul_px (-312699/125000000) (312699/125000000) pt202.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9601212369/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9615672837/10000000000) := sin_encl2 _ (1321/1024) (iadd (9601212369/10000000000) (9615672837/10000000000) (imul_nn (120105329/125000000) (4804229443/5000000000) pt202.2 hd3.1 (by norm_num)) (imul_px (-7213951/10000000000) (7213951/10000000000) pt202.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (376430151/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (773189039/5000000000) := imul_nn (376430151/2500000000) (773189039/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5265023157/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5318407343/10000000000) := imul_nn (5265023157/10000000000) (5318407343/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16197267713/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2035031561/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (102335319/100000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10329811901/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp171 rp172 h1 h2
  have hx4 : (851739/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (855269/524288) := imul_nn (851739/524288) (855269/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1667/1024) (1765/524288) (by norm_num) hx4
  have hc4 : (-302316303/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-537409821/10000000000) := cos_encl2 _ (1667/1024) (isub (-302316303/5000000000) (-537409821/10000000000) (imul_py (-35688927/625000000) (-114203919/2000000000) pt203.1 hd4.1 (by norm_num)) (imul_px (-16804887/5000000000) (16804887/5000000000) pt203.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2495426107/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9985605667/10000000000) := sin_encl2 _ (1667/1024) (iadd (2495426107/2500000000) (9985605667/10000000000) (imul_nn (249590669/250000000) (1996736667/2000000000) pt203.2 hd4.1 (by norm_num)) (imul_nx (-480583/2500000000) (480583/2500000000) pt203.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-28638069/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-251798933/10000000000) := imul_px (-28638069/1000000000) (-251798933/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2338422587/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4729623583/10000000000) := imul_nn (2338422587/5000000000) (4729623583/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15910887023/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3205690711/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7455188537/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3764858871/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp173 rp174 h1 h2
  have hx5 : (1977291/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1985589/1048576) := imul_nn (1977291/1048576) (1985589/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1935/1024) (4149/1048576) (by norm_num) hx5
  have hc5 : (-126893637/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-193573079/625000000) := cos_encl2 _ (1935/1024) (isub (-126893637/400000000) (-193573079/625000000) (imul_py (-626953473/2000000000) (-391842853/1250000000) pt204.1 hd5.1 (by norm_num)) (imul_px (-939339/250000000) (939339/250000000) pt204.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4741740417/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1901672487/2000000000) := sin_encl2 _ (1935/1024) (iadd (4741740417/5000000000) (1901672487/2000000000) (imul_nn (4747942233/5000000000) (9495958803/10000000000) pt204.2 hd5.1 (by norm_num)) (imul_nx (-775227/625000000) (775227/625000000) pt204.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-133226771/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1284445111/10000000000) := imul_px (-133226771/1000000000) (-1284445111/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (491618699/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1996583051/5000000000) := imul_nn (491618699/1250000000) (1996583051/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (14578619313/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3686002111/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9421663333/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9526300793/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp175 rp176 h1 h2
  have hx6 : (1100857/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1105351/524288) := imul_nn (1100857/524288) (1105351/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4309/2048) (2247/524288) (by norm_num) hx6
  have hc6 : (-1279972797/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-504602729/1000000000) := cos_encl2 _ (4309/2048) (isub (-1279972797/2500000000) (-504602729/1000000000) (imul_py (-5082982581/10000000000) (-5082935897/10000000000) pt205.1 hd6.1 (by norm_num)) (imul_px (-36908607/10000000000) (36908607/10000000000) pt205.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4294973581/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (345343827/400000000) := sin_encl2 _ (4309/2048) (iadd (4294973581/5000000000) (345343827/400000000) (imul_nn (269116621/312500000) (1722362193/2000000000) pt205.2 hd6.1 (by norm_num)) (imul_nx (-2178471/1000000000) (2178471/1000000000) pt205.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-243612033/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-59189949/312500000) := imul_px (-243612033/1250000000) (-59189949/312500000) hp6 hc6 (by norm_num)
  have hi6 : (322432523/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1643197261/5000000000) := imul_nn (322432523/1000000000) (1643197261/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (12629723049/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3212482519/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2758456487/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5584749027/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp177 rp178 h1 h2
  have hx7 : (1195567/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1200593/524288) := imul_nn (1195567/524288) (1200593/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (585/256) (2513/524288) (by norm_num) hx7
  have hc7 : (-1646888159/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3257525701/5000000000) := cos_encl2 _ (585/256) (isub (-1646888159/2500000000) (-3257525701/5000000000) (imul_py (-51182341/78125000) (-655126439/1000000000) pt206.1 hd7.1 (by norm_num)) (imul_px (-9053247/2500000000) (9053247/2500000000) pt206.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1504727773/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3793264493/5000000000) := sin_encl2 _ (585/256) (iadd (1504727773/2000000000) (3793264493/5000000000) (imul_nn (7555040531/10000000000) (188878183/250000000) pt206.2 hd7.1 (by norm_num)) (imul_nx (-15700833/5000000000) (15700833/5000000000) pt206.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2307616247/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-449556913/2000000000) := imul_px (-2307616247/10000000000) (-449556913/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (162235091/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2657557141/10000000000) := imul_nn (162235091/625000000) (2657557141/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5161053401/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10602145511/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3082926669/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24996553249/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp179 rp180 h1 h2
  have hx8 : (2555217/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2565807/1048576) := imul_nn (2555217/1048576) (2565807/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5001/2048) (5295/1048576) (by norm_num) hx8
  have hc8 : (-768288571/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-476109331/625000000) := cos_encl2 _ (5001/2048) (isub (-768288571/1000000000) (-476109331/625000000) (imul_py (-3825183137/5000000000) (-1912567183/2500000000) pt207.1 hd8.1 (by norm_num)) (imul_px (-8129859/2500000000) (8129859/2500000000) pt207.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6401153487/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6478499789/10000000000) := sin_encl2 _ (5001/2048) (iadd (6401153487/10000000000) (6478499789/10000000000) (imul_nn (402486599/625000000) (1609966923/2500000000) pt207.2 hd8.1 (by norm_num)) (imul_nx (-38632097/10000000000) (38632097/10000000000) pt207.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2504393873/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-9772577/40000000) := imul_px (-2504393873/10000000000) (-9772577/40000000) hp8 hc8 (by norm_num)
  have hi8 : (410592177/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2111799627/10000000000) := imul_nn (410592177/2000000000) (2111799627/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7817712929/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8159001261/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26716374237/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6777088219/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp181 rp182 h1 h2
  have hx9 : (2699949/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2710867/1048576) := imul_nn (2699949/1048576) (2710867/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1321/512) (5459/1048576) (by norm_num) hx9
  have hc9 : (-8492217331/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8436660819/10000000000) := cos_encl2 _ (1321/512) (isub (-8492217331/10000000000) (-8436660819/10000000000) (imul_py (-846449643/1000000000) (-211609543/250000000) pt208.1 hd9.1 (by norm_num)) (imul_px (-27720901/10000000000) (27720901/10000000000) pt208.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5280548559/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (671094361/1250000000) := sin_encl2 _ (1321/512) (iadd (5280548559/10000000000) (671094361/1250000000) (imul_nn (5324615643/10000000000) (1331171951/2500000000) pt208.2 hd9.1 (by norm_num)) (imul_nx (-11016771/2500000000) (11016771/2500000000) pt208.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2597915377/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2536991481/10000000000) := imul_px (-2597915377/10000000000) (-2536991481/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (396978941/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (821197241/5000000000) := imul_nn (396978941/2500000000) (821197241/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (326237347/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (281100489/500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28304290001/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14375373679/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp183 rp184 h1 h2
  have hx10 : (2829153/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2840735/1048576) := imul_nn (2829153/1048576) (2840735/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5537/2048) (5791/1048576) (by norm_num) hx10
  have hc10 : (-9079527273/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1129068029/1250000000) := cos_encl2 _ (5537/2048) (isub (-9079527273/10000000000) (-1129068029/1250000000) (imul_py (-9056104807/10000000000) (-4527983349/5000000000) pt209.1 hd10.1 (by norm_num)) (imul_px (-11711233/5000000000) (11711233/5000000000) pt209.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4191025223/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (429111871/1000000000) := sin_encl2 _ (5537/2048) (iadd (4191025223/10000000000) (429111871/1000000000) (imul_nn (4241039627/10000000000) (2120552153/5000000000) pt209.2 hd10.1 (by norm_num)) (imul_nx (-12503601/2500000000) (12503601/2500000000) pt209.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-65605613/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-40064053/156250000) := imul_px (-65605613/250000000) (-40064053/156250000) hp10 hc10 (by norm_num)
  have hi10 : (594860371/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1240247273/10000000000) := imul_nn (594860371/5000000000) (1240247273/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (324446629/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (764477597/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (29494010743/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (29990994631/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp185 rp186 h1 h2
  have hx11 : (184129/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (184895/65536) := imul_nn (184129/65536) (184895/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2883/1024) (383/65536) (by norm_num) hx11
  have hc11 : (-37076221/39062500) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1890780093/2000000000) := cos_encl2 _ (2883/1024) (isub (-37076221/39062500) (-1890780093/2000000000) (imul_py (-2368196851/2500000000) (-9472625637/10000000000) pt210.1 hd11.1 (by norm_num)) (imul_px (-4681293/2500000000) (4681293/2500000000) pt210.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (629738353/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (26075733/80000000) := sin_encl2 _ (2883/1024) (iadd (629738353/2000000000) (26075733/80000000) (imul_nn (801012959/2500000000) (1602053277/5000000000) pt210.2 hd11.1 (by norm_num)) (imul_nx (-55360071/10000000000) (55360071/10000000000) pt210.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1302956539/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-636852901/2500000000) := imul_px (-1302956539/5000000000) (-636852901/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (424217177/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (894892847/10000000000) := imul_nn (424217177/5000000000) (894892847/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-5170023/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (15953087/312500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30342445097/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15442943739/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp187 rp188 h1 h2
  have hx12 : (3053453/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3065971/1048576) := imul_nn (3053453/1048576) (3065971/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (747/256) (6259/1048576) (by norm_num) hx12
  have hc12 : (-4882119621/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9737591043/10000000000) := cos_encl2 _ (747/256) (isub (-4882119621/5000000000) (-9737591043/10000000000) (imul_py (-9751001999/10000000000) (-4875414143/5000000000) pt211.1 hd12.1 (by norm_num)) (imul_px (-13237243/10000000000) (13237243/10000000000) pt211.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (269925463/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1137925801/5000000000) := sin_encl2 _ (747/256) (iadd (269925463/1250000000) (1137925801/5000000000) (imul_nn (2217607899/10000000000) (2217647407/10000000000) pt211.2 hd12.1 (by norm_num)) (imul_nx (-11640839/2000000000) (11640839/2000000000) pt211.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1278976363/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-500384663/2000000000) := imul_px (-1278976363/5000000000) (-500384663/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (554825361/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (298104167/5000000000) := imul_nn (554825361/10000000000) (298104167/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-642073193/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1991424531/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (15448635229/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7870523953/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp189 rp190 h1 h2
  have hx13 : (1575807/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1582209/524288) := imul_nn (1575807/524288) (1582209/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (771/256) (3201/524288) (by norm_num) hx13
  have hc13 : (-4961844701/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9907690431/10000000000) := cos_encl2 _ (771/256) (isub (-4961844701/5000000000) (-9907690431/10000000000) (imul_py (-9915782323/10000000000) (-991559751/1000000000) pt212.1 hd13.1 (by norm_num)) (imul_px (-7907079/10000000000) (7907079/10000000000) pt212.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (617263453/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (677815569/5000000000) := sin_encl2 _ (771/256) (iadd (617263453/5000000000) (677815569/5000000000) (imul_nn (161883369/1250000000) (323772773/2500000000) pt212.2 hd13.1 (by norm_num)) (imul_nx (-30270023/5000000000) (30270023/5000000000) pt212.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-124496839/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-609150207/2500000000) := imul_px (-124496839/500000000) (-609150207/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (75901879/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (170069603/5000000000) := imul_nn (75901879/2500000000) (170069603/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-316139347/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4428025359/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (15600438987/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (15911117509/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp191 rp192 h1 h2
  have hx14 : (1621229/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1627923/524288) := imul_nn (1621229/524288) (1627923/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3173/1024) (3347/524288) (by norm_num) hx14
  have hc14 : (-9993515349/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9987828427/10000000000) := cos_encl2 _ (3173/1024) (isub (-9993515349/10000000000) (-9987828427/10000000000) (imul_py (-124884671/125000000) (-624410631/625000000) pt213.1 hd14.1 (by norm_num)) (imul_px (-2741669/10000000000) (2741669/10000000000) pt213.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (365677471/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (246623171/5000000000) := sin_encl2 _ (3173/1024) (iadd (365677471/10000000000) (246623171/5000000000) (imul_nn (42945753/1000000000) (429466283/10000000000) pt213.2 hd14.1 (by norm_num)) (imul_nx (-63780059/10000000000) (63780059/10000000000) pt213.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-60231539/250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-73710949/312500000) := imul_px (-60231539/250000000) (-73710949/312500000) hp14 hc14 (by norm_num)
  have hi14 : (86359299/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (118913057/10000000000) := imul_nn (86359299/10000000000) (118913057/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-933436389/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6786775727/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (31287237273/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1277645923/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp193 rp194 h1 h2
  have hx15 : (3327325/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3340963/1048576) := imul_nn (3327325/1048576) (3340963/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (407/128) (6819/1048576) (by norm_num) hx15
  have hc15 : (-499761077/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4995028371/5000000000) := cos_encl2 _ (407/128) (isub (-499761077/500000000) (-4995028371/5000000000) (imul_py (-9992744791/10000000000) (-9992533491/10000000000) pt214.1 hd15.1 (by norm_num)) (imul_nx (-2476749/10000000000) (2476749/10000000000) pt214.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-222920101/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-63172881/2000000000) := sin_encl2 _ (407/128) (iadd (-222920101/5000000000) (-63172881/2000000000) (imul_py (-380856331/10000000000) (-95212069/2500000000) pt214.2 hd15.1 (by norm_num)) (imul_nx (-64983871/10000000000) (64983871/10000000000) pt214.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2321699751/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1135959389/5000000000) := imul_px (-2321699751/10000000000) (-1135959389/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-20712039/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-17958313/2500000000) := imul_px (-20712039/2000000000) (-17958313/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-9789190863/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1811738901/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (15591838539/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (31869314823/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp195 rp196 h1 h2
  have hx16 : (3406957/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3421075/1048576) := imul_nn (3406957/1048576) (3421075/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1667/512) (7059/1048576) (by norm_num) hx16
  have hc16 : (-4971231139/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2481721443/2500000000) := cos_encl2 _ (1667/512) (isub (-4971231139/5000000000) (-2481721443/2500000000) (imul_py (-4967393293/5000000000) (-1241820183/1250000000) pt215.1 hd16.1 (by norm_num)) (imul_nx (-1918923/2500000000) (1918923/2500000000) pt215.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-30176577/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-268318883/2500000000) := sin_encl2 _ (1667/512) (iadd (-30176577/250000000) (-268318883/2500000000) (imul_py (-45607289/400000000) (-1140156387/10000000000) pt215.2 hd16.1 (by norm_num)) (imul_nx (-13376171/2000000000) (13376171/2000000000) pt215.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1115239879/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2179262707/10000000000) := imul_px (-1115239879/5000000000) (-2179262707/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-270791047/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-117808817/5000000000) := imul_px (-270791047/10000000000) (-117808817/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-12019670621/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2809489303/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (30912886031/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (31633697189/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp197 rp198 h1 h2
  have hx17 : (3481133/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3495379/1048576) := imul_nn (3481133/1048576) (3495379/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6813/2048) (7123/1048576) (by norm_num) hx17
  have hc17 : (-615108647/625000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9816511493/10000000000) := cos_encl2 _ (6813/2048) (isub (-615108647/625000000) (-9816511493/10000000000) (imul_py (-2457309579/2500000000) (-9829011529/10000000000) pt216.1 hd17.1 (by norm_num)) (imul_nx (-3125009/2500000000) (3125009/2500000000) pt216.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-953449537/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-443329037/2500000000) := sin_encl2 _ (6813/2048) (iadd (-953449537/5000000000) (-443329037/2500000000) (imul_py (-46003221/250000000) (-920043191/5000000000) pt216.2 hd17.1 (by norm_num)) (imul_nx (-33385117/5000000000) (33385117/5000000000) pt216.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-534223763/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1042377869/5000000000) := imul_px (-534223763/2500000000) (-1042377869/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-414036937/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-18830167/500000000) := imul_px (-414036937/10000000000) (-18830167/500000000) hp17 hs17 (by norm_num)
  have hS17 : (-14156565673/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-266454259/200000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (15249424547/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (31257093849/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp199 rp200 h1 h2
  have hx18 : (443961/131072) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (445767/131072) := imul_nn (443961/131072) (445767/131072) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6951/2048) (903/131072) (by norm_num) hx18
  have hc18 : (-485012049/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1933119029/2000000000) := cos_encl2 _ (6951/2048) (isub (-485012049/500000000) (-1933119029/2000000000) (imul_py (-15129739/15625000) (-1936560633/2000000000) pt217.1 hd18.1 (by norm_num)) (imul_nx (-860401/500000000) (860401/500000000) pt217.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-320560411/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-486200907/2000000000) := sin_encl2 _ (6951/2048) (iadd (-320560411/1250000000) (-486200907/2000000000) (imul_py (-49955471/200000000) (-2497714273/10000000000) pt217.2 hd18.1 (by norm_num)) (imul_nx (-33354869/5000000000) (33354869/5000000000) pt217.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2042266733/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-3885807/19531250) := imul_px (-2042266733/10000000000) (-3885807/19531250) hp18 hc18 (by norm_num)
  have hi18 : (-107984099/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-500389693/10000000000) := imul_px (-107984099/2000000000) (-500389693/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-8099416203/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-7656123067/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (29958928599/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (7689176039/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp288 rp289 h1 h2
  have hx19 : (1809063/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1816409/524288) := imul_nn (1809063/524288) (1816409/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7081/2048) (3673/524288) (by norm_num) hx19
  have hc19 : (-9526854603/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4741544157/5000000000) := cos_encl2 _ (7081/2048) (isub (-9526854603/10000000000) (-4741544157/5000000000) (imul_py (-4752544043/5000000000) (-9504854831/10000000000) pt218.1 hd19.1 (by norm_num)) (imul_nx (-21766517/10000000000) (21766517/10000000000) pt218.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-396695727/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1520155069/5000000000) := sin_encl2 _ (7081/2048) (iadd (-396695727/1250000000) (-1520155069/5000000000) (imul_py (-31069761/100000000) (-1553449927/5000000000) pt218.2 hd19.1 (by norm_num)) (imul_nx (-16647429/2500000000) (16647429/2500000000) pt218.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1948147123/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-236886921/1250000000) := imul_px (-1948147123/10000000000) (-236886921/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-324481341/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-24302959/400000000) := imul_px (-324481341/5000000000) (-24302959/400000000) hp19 hs19 (by norm_num)
  have hS19 : (-18146979529/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-8603670751/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (29309965917/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (30149130181/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp290 rp291 h1 h2
  have hx20 : (3681015/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3695881/1048576) := imul_nn (3681015/1048576) (3695881/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1801/512) (7433/1048576) (by norm_num) hx20
  have hc20 : (-9327491/10000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1855039937/2000000000) := cos_encl2 _ (1801/512) (isub (-9327491/10000000) (-1855039937/2000000000) (imul_py (-9301462191/10000000000) (-4650614247/5000000000) pt219.1 hd20.1 (by norm_num)) (imul_nx (-26028809/10000000000) (26028809/10000000000) pt219.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3737828313/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3605866227/10000000000) := sin_encl2 _ (1801/512) (iadd (-3737828313/10000000000) (-3605866227/10000000000) (imul_py (-1835946699/5000000000) (-1835900571/5000000000) pt219.2 hd20.1 (by norm_num)) (imul_nx (-13186983/2000000000) (13186983/2000000000) pt219.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-37107247/200000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-901139809/5000000000) := imul_px (-37107247/200000000) (-901139809/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-743503899/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-350330959/5000000000) := imul_px (-743503899/10000000000) (-350330959/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-20002341879/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-29702533/15625000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (14283231009/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (29448468263/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp292 rp293 h1 h2
  have hx21 : (1870315/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1878037/524288) := imul_nn (1870315/524288) (1878037/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7321/2048) (3861/524288) (by norm_num) hx21
  have hc21 : (-9107538333/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9045476551/10000000000) := cos_encl2 _ (7321/2048) (isub (-9107538333/10000000000) (-9045476551/10000000000) (imul_py (-1815326101/2000000000) (-9076384379/10000000000) pt220.1 hd21.1 (by norm_num)) (imul_nx (-7726957/2500000000) (7726957/2500000000) pt220.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-2131919587/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2065019897/5000000000) := sin_encl2 _ (7321/2048) (iadd (-2131919587/5000000000) (-2065019897/5000000000) (imul_py (-1049249097/2500000000) (-209844129/500000000) pt220.2 hd21.1 (by norm_num)) (imul_nx (-33421393/5000000000) (33421393/5000000000) pt220.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-441146171/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-855682061/5000000000) := imul_px (-441146171/2500000000) (-855682061/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-413059217/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-390692623/5000000000) := imul_px (-413059217/5000000000) (-390692623/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-21766926563/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-10360492621/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (866885737/312500000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (28667083017/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (9389196437/10000000000) (10033192713/10000000000) hM hS21 (by norm_num)
  have e2 := imul_nn (32508215137/10000000000) (33728614863/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (-9264069591/2500000000) (-17969323281/5000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (484113321/1000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (3911580507/5000000000) := iadd (484113321/1000000000) (3911580507/5000000000) (iadd (20948705787/5000000000) (5470225947/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5122029907/2000000000) (-1214120229/500000000) hT hS21 (by norm_num)
  have f2 := imul_py (-13213733579/10000000000) (-6284921593/5000000000) hM hI21 (by norm_num)
  have f3 := icmul (-8674243557/5000000000) (-8204545083/5000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (3368783817/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (6279816113/10000000000) := isub (3368783817/10000000000) (6279816113/10000000000) (isub (-13040306349/10000000000) (-11068671001/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (484113321/1000000000)^2 ≤ PRe 21 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3368783817/10000000000)^2 ≤ PIm 21 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 21 σ t (69/128) (35/64) (753/640) (406323/2097152) (484113321/1000000000) (3368783817/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (753/640) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨24, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (753/640) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp167 rp168 h1 h2
  have hx2 : (427573/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429515/524288) := imul_nn (427573/524288) (429515/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (837/1024) (971/524288) (by norm_num) hx2
  have hc2 : (6827804443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6854832111/10000000000) := cos_encl2 _ (837/1024) (isub (6827804443/10000000000) (6854832111/10000000000) (imul_nn (684131241/1000000000) (427582759/625000000) pt243.1 hd2.1 (by norm_num)) (imul_px (-13507967/10000000000) (13507967/10000000000) pt243.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7280895383/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1461249729/2000000000) := sin_encl2 _ (837/1024) (iadd (7280895383/10000000000) (1461249729/2000000000) (imul_nn (7293565759/10000000000) (7293578269/10000000000) pt243.2 hd2.1 (by norm_num)) (imul_px (-1583797/1250000000) (1583797/1250000000) pt243.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4673639323/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4717619647/10000000000) := imul_nn (4673639323/10000000000) (4717619647/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1245945137/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1257073171/2500000000) := imul_nn (1245945137/2500000000) (1257073171/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (14673639323/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14717619647/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1245945137/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1257073171/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp169 rp170 h1 h2
  have hx3 : (1354873/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1360775/1048576) := imul_nn (1354873/1048576) (1360775/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (663/512) (2951/1048576) (by norm_num) hx3
  have hc3 : (539358943/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2750963047/10000000000) := cos_encl2 _ (663/512) (isub (539358943/2000000000) (2750963047/10000000000) (imul_nn (2723873487/10000000000) (108955371/400000000) pt244.1 hd3.1 (by norm_num)) (imul_px (-6769693/2500000000) (6769693/2500000000) pt244.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2403542459/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9629539559/10000000000) := sin_encl2 _ (663/512) (iadd (2403542459/2500000000) (9629539559/10000000000) (imul_nn (1924367129/2000000000) (7697499/8000000) pt244.2 hd3.1 (by norm_num)) (imul_px (-7665809/10000000000) (7665809/10000000000) pt244.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (295768619/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1521551567/10000000000) := imul_nn (295768619/2000000000) (1521551567/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1318032163/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5326076997/10000000000) := imul_nn (1318032163/2500000000) (5326076997/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8076241209/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8119585607/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (25639773/25000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10354369681/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp171 rp172 h1 h2
  have hx4 : (1710221/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1710221/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3347/2048) (3443/1048576) (by norm_num) hx4
  have hc4 : (-333576381/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-601611601/10000000000) := cos_encl2 _ (3347/2048) (isub (-333576381/5000000000) (-601611601/10000000000) (imul_py (-158595973/2500000000) (-634380471/10000000000) pt245.1 hd4.1 (by norm_num)) (imul_px (-3276887/1000000000) (3276887/1000000000) pt245.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720769/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9981940569/10000000000) := sin_encl2 _ (3347/2048) (iadd (9977720769/10000000000) (9981940569/10000000000) (imul_nn (9979803769/10000000000) (9979857569/10000000000) pt245.2 hd4.1 (by norm_num)) (imul_nx (-2083/10000000) (2083/10000000) pt245.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-63198599/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-281880147/10000000000) := imul_px (-63198599/2000000000) (-281880147/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (584372333/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4727887631/10000000000) := imul_nn (584372333/1250000000) (4727887631/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15836489423/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15957291067/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1866360983/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (471320541/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp173 rp174 h1 h2
  have hx5 : (496397/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (498419/262144) := imul_nn (496397/262144) (498419/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1943/1024) (1011/262144) (by norm_num) hx5
  have hc5 : (-324538523/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3172307151/10000000000) := cos_encl2 _ (1943/1024) (isub (-324538523/1000000000) (-3172307151/10000000000) (imul_py (-3208858123/10000000000) (-1604417129/5000000000) pt246.1 hd5.1 (by norm_num)) (imul_px (-36527107/10000000000) (36527107/10000000000) pt246.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (472936649/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4741777181/5000000000) := sin_encl2 _ (1943/1024) (iadd (472936649/500000000) (4741777181/5000000000) (imul_nn (2367777113/2500000000) (947117889/1000000000) pt246.2 hd5.1 (by norm_num)) (imul_nx (-773467/625000000) (773467/625000000) pt246.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1362943659/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-657802991/5000000000) := imul_px (-1362943659/10000000000) (-657802991/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (784537253/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (796549523/2000000000) := imul_nn (784537253/2000000000) (796549523/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (3618386441/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2928337017/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18853574129/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19065004927/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp175 rp176 h1 h2
  have hx6 : (34539/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34539/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2163/1024) (69/16384) (by norm_num) hx6
  have hc6 : (-1297595117/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-511815663/1000000000) := cos_encl2 _ (2163/1024) (isub (-1297595117/2500000000) (-511815663/1000000000) (imul_py (-1288572851/2500000000) (-2577122847/5000000000) pt247.1 hd6.1 (by norm_num)) (imul_px (-4511133/1250000000) (4511133/1250000000) pt247.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2136884781/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8591028951/10000000000) := sin_encl2 _ (2163/1024) (iadd (2136884781/2500000000) (8591028951/10000000000) (imul_nn (214231151/250000000) (1713864407/2000000000) pt247.2 hd6.1 (by norm_num)) (imul_nx (-5426729/2500000000) (5426729/2500000000) pt247.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-987864071/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1921152859/10000000000) := imul_px (-987864071/5000000000) (-1921152859/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (641681387/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1635095709/5000000000) := imul_nn (641681387/2000000000) (1635095709/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (6248908811/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6360266113/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2757747633/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4467039269/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp177 rp178 h1 h2
  have hx7 : (300061/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (301283/131072) := imul_nn (300061/131072) (301283/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2349/1024) (611/131072) (by norm_num) hx7
  have hc7 : (-6652437153/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-822808429/1250000000) := cos_encl2 _ (2349/1024) (isub (-6652437153/10000000000) (-822808429/1250000000) (imul_py (-6617488243/10000000000) (-3308708171/5000000000) pt248.1 hd7.1 (by norm_num)) (imul_px (-3494891/1000000000) (3494891/1000000000) pt248.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7466326843/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7528103941/10000000000) := sin_encl2 _ (2349/1024) (iadd (7466326843/10000000000) (7528103941/10000000000) (imul_nn (3748587331/5000000000) (3748628061/5000000000) pt248.2 hd7.1 (by norm_num)) (imul_nx (-30847819/10000000000) (30847819/10000000000) pt248.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-116517263/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-454208809/2000000000) := imul_px (-116517263/500000000) (-454208809/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (643997/2500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1318545439/5000000000) := imul_nn (643997/2500000) (1318545439/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (5083736181/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10449488181/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3079746133/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24972287223/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp179 rp180 h1 h2
  have hx8 : (1282719/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1288033/524288) := imul_nn (1282719/524288) (1288033/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5021/2048) (2657/524288) (by norm_num) hx8
  have hc8 : (-7745145767/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7680534811/10000000000) := cos_encl2 _ (5021/2048) (isub (-7745145767/10000000000) (-7680534811/10000000000) (imul_py (-1928222453/2500000000) (-3856395383/5000000000) pt249.1 hd8.1 (by norm_num)) (imul_px (-6451191/2000000000) (6451191/2000000000) pt249.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6325681883/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (800492347/1250000000) := sin_encl2 _ (5021/2048) (iadd (6325681883/10000000000) (800492347/1250000000) (imul_nn (3182384731/5000000000) (6364851197/10000000000) pt249.2 hd8.1 (by norm_num)) (imul_nx (-39087579/10000000000) (39087579/10000000000) pt249.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2524688813/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1231640327/5000000000) := imul_px (-2524688813/10000000000) (-1231640327/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2028755833/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2087494939/10000000000) := imul_nn (2028755833/10000000000) (2087494939/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7642783549/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7986207527/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26666724897/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13529891081/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp181 rp182 h1 h2
  have hx9 : (2710749/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2721571/1048576) := imul_nn (2710749/1048576) (2721571/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5305/2048) (5411/1048576) (by norm_num) hx9
  have hc9 : (-854567717/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8491508081/10000000000) := cos_encl2 _ (5305/2048) (isub (-854567717/1000000000) (-8491508081/10000000000) (imul_py (-8518649337/10000000000) (-4259267957/5000000000) pt250.1 hd9.1 (by norm_num)) (imul_px (-27027833/10000000000) (27027833/10000000000) pt250.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5193586453/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1056314861/2000000000) := sin_encl2 _ (5305/2048) (iadd (5193586453/10000000000) (1056314861/2000000000) (imul_nn (523754551/1000000000) (327350953/625000000) pt250.2 hd9.1 (by norm_num)) (imul_nx (-43959057/10000000000) (43959057/10000000000) pt250.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1307134831/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1276742311/5000000000) := imul_px (-1307134831/5000000000) (-1276742311/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (390441339/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (807862221/5000000000) := imul_nn (390441339/2500000000) (807862221/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (5028513887/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1086544581/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28228490253/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7168876651/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp183 rp184 h1 h2
  have hx10 : (710091/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (713013/262144) := imul_nn (710091/262144) (713013/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5559/2048) (1461/262144) (by norm_num) hx10
  have hc10 : (-4562116729/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2269476379/2500000000) := cos_encl2 _ (5559/2048) (isub (-4562116729/5000000000) (-2269476379/2500000000) (imul_py (-9101140161/10000000000) (-9100998813/10000000000) pt251.1 hd10.1 (by norm_num)) (imul_px (-23093297/10000000000) (23093297/10000000000) pt251.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1023197903/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (26214389/62500000) := sin_encl2 _ (5559/2048) (iadd (1023197903/2500000000) (26214389/62500000) (imul_nn (4143514749/10000000000) (4143579103/10000000000) pt251.2 hd10.1 (by norm_num)) (imul_nx (-50723137/10000000000) (50723137/10000000000) pt251.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-527429159/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-20132627/78125000) := imul_px (-527429159/2000000000) (-20132627/78125000) hp10 hc10 (by norm_num)
  have hi10 : (1161834829/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (606132371/5000000000) := imul_nn (1161834829/10000000000) (606132371/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (597842023/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2855746649/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14695162541/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (14943885673/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp185 rp186 h1 h2
  have hx11 : (1478915/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1485053/524288) := imul_nn (1478915/524288) (1485053/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5789/2048) (3069/524288) (by norm_num) hx11
  have hc11 : (-9526304727/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-296558693/312500000) := cos_encl2 _ (5789/2048) (isub (-9526304727/10000000000) (-296558693/312500000) (imul_py (-4754086451/5000000000) (-9508010001/10000000000) pt252.1 hd11.1 (by norm_num)) (imul_px (-725273/400000000) (725273/400000000) pt252.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1520906139/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1576590219/5000000000) := sin_encl2 _ (5789/2048) (iadd (1520906139/5000000000) (1576590219/5000000000) (imul_nn (3097469823/10000000000) (3097522893/10000000000) pt252.2 hd11.1 (by norm_num)) (imul_nx (-11131509/2000000000) (11131509/2000000000) pt252.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-261546533/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2557106019/10000000000) := imul_px (-261546533/1000000000) (-2557106019/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (819635019/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (865711769/10000000000) := imul_nn (819635019/10000000000) (865711769/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-112048619/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (29864063/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30209960101/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6150696623/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp187 rp188 h1 h2
  have hx12 : (3065667/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3078333/1048576) := imul_nn (3065667/1048576) (3078333/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (375/128) (6333/1048576) (by norm_num) hx12
  have hc12 : (-4894511309/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1952687783/2000000000) := cos_encl2 _ (375/128) (isub (-4894511309/5000000000) (-1952687783/2000000000) (imul_py (-122203999/125000000) (-9776141613/10000000000) pt253.1 hd12.1 (by norm_num)) (imul_px (-6351349/5000000000) (6351349/5000000000) pt253.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2044144583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (270284181/1250000000) := sin_encl2 _ (375/128) (iadd (2044144583/10000000000) (270284181/1250000000) (imul_nn (420637967/2000000000) (525807049/2500000000) pt253.2 hd12.1 (by norm_num)) (imul_nx (-14761313/2500000000) (14761313/2500000000) pt253.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-512889053/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1254282263/5000000000) := imul_px (-512889053/2000000000) (-1254282263/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (262605657/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (566454091/10000000000) := imul_nn (262605657/5000000000) (566454091/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2788542503/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-276240487/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (6147034283/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (15659968603/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp189 rp190 h1 h2
  have hx13 : (3164417/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3177215/1048576) := imul_nn (3164417/1048576) (3177215/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6193/2048) (6399/1048576) (by norm_num) hx13
  have hc13 : (-9938016509/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9923503317/10000000000) := cos_encl2 _ (6193/2048) (isub (-9938016509/10000000000) (-9923503317/10000000000) (imul_py (-9930852373/10000000000) (-9930667453/10000000000) pt254.1 hd13.1 (by norm_num)) (imul_px (-895517/1250000000) (895517/1250000000) pt254.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (13916623/125000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (246911797/2000000000) := sin_encl2 _ (6193/2048) (iadd (13916623/125000000) (246911797/2000000000) (imul_nn (586966741/5000000000) (1173955343/10000000000) pt254.2 hd13.1 (by norm_num)) (imul_nx (-30301821/5000000000) (30301821/5000000000) pt254.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2493531571/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-488097939/2000000000) := imul_px (-2493531571/10000000000) (-488097939/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (27380149/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (309761189/10000000000) := imul_nn (27380149/1000000000) (309761189/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2641037037/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4650413591/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6201794581/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (6325939679/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp191 rp192 h1 h2
  have hx14 : (3255845/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3269083/1048576) := imul_nn (3255845/1048576) (3269083/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1593/512) (6619/1048576) (by norm_num) hx14
  have hc14 : (-249933269/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249163923/1250000000) := cos_encl2 _ (1593/512) (isub (-249933269/250000000) (-1249163923/1250000000) (imul_py (-4997710321/5000000000) (-4997610751/5000000000) pt255.1 hd14.1 (by norm_num)) (imul_px (-955059/5000000000) (955059/5000000000) pt255.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (239498261/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (73138777/2000000000) := sin_encl2 _ (1593/512) (iadd (239498261/10000000000) (73138777/2000000000) (imul_nn (151296529/5000000000) (18912443/625000000) pt255.2 hd14.1 (by norm_num)) (imul_nx (-63094797/10000000000) (63094797/10000000000) pt255.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-602545347/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-590011309/2500000000) := imul_px (-602545347/2500000000) (-590011309/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (7070063/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (88162393/10000000000) := imul_nn (7070063/1250000000) (88162393/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3846127731/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7010458827/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (31065533409/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (7929465197/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp193 rp194 h1 h2
  have hx15 : (1670319/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1677137/524288) := imul_nn (1670319/524288) (1677137/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3269/1024) (3409/524288) (by norm_num) hx15
  have hc15 : (-4995202803/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9983592419/10000000000) := cos_encl2 _ (3269/1024) (isub (-4995202803/5000000000) (-9983592419/10000000000) (imul_py (-2496776143/2500000000) (-9986893453/10000000000) pt256.1 hd15.1 (by norm_num)) (imul_nx (-1650517/5000000000) (1650517/5000000000) pt256.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-286310459/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-442734851/10000000000) := sin_encl2 _ (3269/1024) (iadd (-286310459/5000000000) (-442734851/10000000000) (imul_py (-507683251/10000000000) (-253836259/5000000000) pt256.2 hd15.1 (by norm_num)) (imul_nx (-64937667/10000000000) (64937667/10000000000) pt256.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1160290551/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-90817947/400000000) := imul_px (-1160290551/5000000000) (-90817947/400000000) hp15 hc15 (by norm_num)
  have hi15 : (-133008943/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-25171469/2500000000) := imul_px (-133008943/10000000000) (-25171469/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-2503209141/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4640453751/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (15466262233/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (247009179/78125000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp195 rp196 h1 h2
  have hx16 : (3420443/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3434213/1048576) := imul_nn (3420443/1048576) (3434213/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3347/1024) (6885/1048576) (by norm_num) hx16
  have hc16 : (-4963912713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-396439343/400000000) := cos_encl2 _ (3347/1024) (isub (-4963912713/5000000000) (-396439343/400000000) (imul_py (-1239938927/1250000000) (-1983859517/2000000000) pt257.1 hd16.1 (by norm_num)) (imul_nx (-831401/1000000000) (831401/1000000000) pt257.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-665672081/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-240210579/2000000000) := sin_encl2 _ (3347/1024) (iadd (-665672081/5000000000) (-240210579/2000000000) (imul_py (-1266212177/10000000000) (-15827311/125000000) pt257.2 hd16.1 (by norm_num)) (imul_nx (-13026397/2000000000) (13026397/2000000000) pt257.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-139199759/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-543942919/2500000000) := imul_px (-139199759/625000000) (-543942919/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (-18667007/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-65917193/2500000000) := imul_px (-18667007/625000000) (-65917193/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-3060008177/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-5728339589/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15316926177/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1567675307/500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp197 rp198 h1 h2
  have hx17 : (1747689/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1754903/524288) := imul_nn (1747689/524288) (1754903/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6841/2048) (3607/524288) (by norm_num) hx17
  have hc17 : (-9816745517/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9789347403/10000000000) := cos_encl2 _ (6841/2048) (isub (-9816745517/10000000000) (-9789347403/10000000000) (imul_py (-9803162461/10000000000) (-9802930459/10000000000) pt258.1 hd17.1 (by norm_num)) (imul_nx (-848941/625000000) (848941/625000000) pt258.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-2041780657/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1906846207/10000000000) := sin_encl2 _ (6841/2048) (iadd (-2041780657/10000000000) (-1906846207/10000000000) (imul_py (-394867359/2000000000) (-1974290069/10000000000) pt258.2 hd17.1 (by norm_num)) (imul_nx (-33721931/5000000000) (33721931/5000000000) pt258.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2131468463/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-519746709/2500000000) := imul_px (-2131468463/10000000000) (-519746709/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-88664641/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-202480717/5000000000) := imul_px (-88664641/2000000000) (-202480717/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-14371501171/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-6767833007/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (30190529149/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (15474272353/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp199 rp200 h1 h2
  have hx18 : (3565895/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3580601/1048576) := imul_nn (3565895/1048576) (3580601/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6979/2048) (7353/1048576) (by norm_num) hx18
  have hc18 : (-9666421787/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4814650313/5000000000) := cos_encl2 _ (6979/2048) (isub (-9666421787/10000000000) (-4814650313/5000000000) (imul_py (-9647979813/10000000000) (-48238713/50000000) pt259.1 hd18.1 (by norm_num)) (imul_nx (-9220987/5000000000) (9220987/5000000000) pt259.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1348788191/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-640550341/2500000000) := sin_encl2 _ (6979/2048) (iadd (-1348788191/5000000000) (-640550341/2500000000) (imul_py (-657480301/2500000000) (-1314928271/5000000000) pt259.2 hd18.1 (by norm_num)) (imul_nx (-33827589/5000000000) (33827589/5000000000) pt259.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2035146517/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-495515611/2500000000) := imul_px (-2035146517/10000000000) (-495515611/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (-567941613/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-263697401/5000000000) := imul_px (-567941613/10000000000) (-263697401/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-2050830961/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-7758864229/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1851411721/625000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1901321869/625000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp288 rp289 h1 h2
  have hx19 : (113517/32768) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (113971/32768) := imul_nn (113517/32768) (113971/32768) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7109/2048) (227/32768) (by norm_num) hx19
  have hc19 : (-9484144639/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9439074101/10000000000) := cos_encl2 _ (7109/2048) (isub (-9484144639/10000000000) (-9439074101/10000000000) (imul_py (-1182715361/1250000000) (-2365373963/2500000000) pt260.1 hd19.1 (by norm_num)) (imul_nx (-22421751/10000000000) (22421751/10000000000) pt260.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3302180047/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-792752599/2500000000) := sin_encl2 _ (7109/2048) (iadd (-3302180047/10000000000) (-792752599/2500000000) (imul_py (-1618317027/5000000000) (-3236556389/10000000000) pt260.2 hd19.1 (by norm_num)) (imul_nx (-65545993/10000000000) (65545993/10000000000) pt260.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-24242667/125000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1886299591/10000000000) := imul_px (-24242667/125000000) (-1886299591/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-135052603/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-126738609/2000000000) := imul_px (-135052603/2000000000) (-126738609/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-2293257631/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-17404028049/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (28947324521/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (29787456859/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp290 rp291 h1 h2
  have hx20 : (461985/131072) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (463839/131072) := imul_nn (461985/131072) (463839/131072) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7233/2048) (927/131072) (by norm_num) hx20
  have hc20 : (-9275434999/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-461070369/500000000) := cos_encl2 _ (7233/2048) (isub (-9275434999/10000000000) (-461070369/500000000) (imul_py (-4624268421/5000000000) (-9248305537/10000000000) pt261.1 hd20.1 (by norm_num)) (imul_nx (-26898157/10000000000) (26898157/10000000000) pt261.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1934320419/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3737726113/10000000000) := sin_encl2 _ (7233/2048) (iadd (-1934320419/5000000000) (-3737726113/10000000000) (imul_py (-760646207/2000000000) (-950783979/2500000000) pt261.2 hd20.1 (by norm_num)) (imul_nx (-65409803/10000000000) (65409803/10000000000) pt261.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1845007717/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-358365429/2000000000) := imul_px (-1845007717/10000000000) (-358365429/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-153904851/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-363141917/5000000000) := imul_px (-153904851/2000000000) (-363141917/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-4038213753/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-9597927597/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (14088900133/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1162446921/400000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp292 rp293 h1 h2
  have hx21 : (3756073/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3771351/1048576) := imul_nn (3756073/1048576) (3771351/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7351/2048) (7639/1048576) (by norm_num) hx21
  have hc21 : (-9045720383/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8982399341/10000000000) := cos_encl2 _ (7351/2048) (isub (-9045720383/10000000000) (-8982399341/10000000000) (imul_py (-1802835893/2000000000) (-9013940259/10000000000) pt262.1 hd21.1 (by norm_num)) (imul_nx (-15770459/5000000000) (15770459/5000000000) pt262.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-439516917/1000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4263715553/10000000000) := sin_encl2 _ (7351/2048) (iadd (-439516917/1000000000) (-4263715553/10000000000) (imul_py (-4329499807/10000000000) (-1082346229/2500000000) pt262.2 hd21.1 (by norm_num)) (imul_nx (-65669363/10000000000) (65669363/10000000000) pt262.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-876303731/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1699430193/10000000000) := imul_px (-876303731/5000000000) (-1699430193/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-106445451/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-201669027/2500000000) := imul_px (-106445451/1250000000) (-201669027/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-21943676227/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-20895285387/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (13663118329/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (28254496917/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp294 rp295 h1 h2
  have hx22 : (953363/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (957165/262144) := imul_nn (953363/262144) (957165/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7463/2048) (1901/262144) (by norm_num) hx22
  have hc22 : (-4399487187/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4364449441/5000000000) := cos_encl2 _ (7463/2048) (isub (-4399487187/5000000000) (-4364449441/5000000000) (imul_py (-8764051849/10000000000) (-8763821407/10000000000) pt263.1 hd22.1 (by norm_num)) (imul_nx (-1396901/400000000) (1396901/400000000) pt263.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1219824783/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-148501977/312500000) := sin_encl2 _ (7463/2048) (iadd (-1219824783/2500000000) (-148501977/312500000) (imul_py (-4815744511/10000000000) (-963123577/2000000000) pt263.2 hd22.1 (by norm_num)) (imul_nx (-63554621/10000000000) (63554621/10000000000) pt263.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-415645097/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-160998479/1000000000) := imul_px (-415645097/2500000000) (-160998479/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-184390287/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-876485073/10000000000) := imul_px (-184390287/2000000000) (-876485073/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-4721251323/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-22505270177/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (26404285223/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (6844502961/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp296 rp297 h1 h2
  have hx23 : (3867961/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3883719/1048576) := imul_nn (3867961/1048576) (3883719/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3785/1024) (7879/1048576) (by norm_num) hx23
  have hc23 : (-4270089447/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-423039433/500000000) := cos_encl2 _ (3785/1024) (isub (-4270089447/5000000000) (-423039433/500000000) (imul_py (-2125150941/2500000000) (-850036379/1000000000) pt264.1 hd23.1 (by norm_num)) (imul_nx (-3957513/1000000000) (3957513/1000000000) pt264.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-213229043/400000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1300707579/2500000000) := sin_encl2 _ (3785/1024) (iadd (-213229043/400000000) (-1300707579/2500000000) (imul_py (-2633426269/5000000000) (-5266703853/10000000000) pt264.2 hd23.1 (by norm_num)) (imul_nx (-63873537/10000000000) (63873537/10000000000) pt264.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1575472957/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1523054983/10000000000) := imul_px (-1575472957/10000000000) (-1523054983/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-491700167/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-936578959/10000000000) := imul_px (-491700167/5000000000) (-936578959/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-6295432393/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-600708129/250000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (25420884889/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (5288286577/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (378103/2097152) := rpow_mid 24 (by norm_num) rp298 rp299 h1 h2
  have hx24 : (3920717/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3936435/1048576) := imul_nn (3920717/1048576) (3936435/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7673/2048) (7859/1048576) (by norm_num) hx24
  have hc24 : (-8267709037/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1022777841/1250000000) := cos_encl2 _ (7673/2048) (isub (-8267709037/10000000000) (-1022777841/1250000000) (imul_py (-514067587/625000000) (-8224850373/10000000000) pt265.1 hd24.1 (by norm_num)) (imul_nx (-8525529/2000000000) (8525529/2000000000) pt265.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-229967191/400000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2812863633/5000000000) := sin_encl2 _ (7673/2048) (iadd (-229967191/400000000) (-2812863633/5000000000) (imul_py (-2843766697/5000000000) (-5687373647/10000000000) pt265.2 hd24.1 (by norm_num)) (imul_nx (-61646381/10000000000) (61646381/10000000000) pt265.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-186326837/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-287804723/2000000000) := imul_px (-186326837/1250000000) (-287804723/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1036540089/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-989407727/10000000000) := imul_px (-1036540089/10000000000) (-989407727/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-6668086067/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-1018693951/400000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (30480431/12500000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (12726012579/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_nx (11539892413/10000000000) (12294283687/10000000000) hM hS24 (by norm_num)
  have e2 := imul_nn (14344852839/5000000000) (15032602359/5000000000) hT hI24 (by norm_num)
  have e3 := icmul (-558980511/156250000) (-863414169/250000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (4454845387/10000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (1564584329/2000000000) := iadd (4454845387/10000000000) (1564584329/2000000000) (iadd (40229598091/10000000000) (8471897681/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-31506706667/10000000000) (-29963927543/10000000000) hT hS24 (by norm_num)
  have f2 := imul_py (-11731792847/10000000000) (-11049156237/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (-3109620267/1250000000) (-2968223181/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (1644117509/5000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (83060343/125000000) := isub (1644117509/5000000000) (83060343/125000000) (isub (-2045755043/1000000000) (-2279016837/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4454845387/10000000000)^2 ≤ PRe 24 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1644117509/5000000000)^2 ≤ PIm 24 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 24 σ t (69/128) (35/64) (189/160) (378103/2097152) (4454845387/10000000000) (1644117509/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (93/80) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  rcases le_total t (75/64) with g1 | g1
  · 
    rcases le_total σ (69/128) with g2 | g2
    · 
      rcases le_total t (747/640) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      rcases le_total t (747/640) with g4 | g4
      · 
        exact bx2 σ t g2 h2 h3 g4
      · 
        exact bx3 σ t g2 h2 g4 g1
  · 
    rcases le_total σ (69/128) with g5 | g5
    · 
      rcases le_total t (753/640) with g6 | g6
      · 
        exact bx4 σ t h1 g5 g1 g6
      · 
        exact bx5 σ t h1 g5 g6 h4
    · 
      rcases le_total t (753/640) with g7 | g7
      · 
        exact bx6 σ t g5 h2 g1 g7
      · 
        exact bx7 σ t g5 h2 g7 h4

theorem zeta_ne_zero_rect (s : ℂ) : (17/32) ≤ s.re → s.re ≤ (35/64) → (93/80) ≤ |s.im| → |s.im| ≤ (189/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c82
end EM

#print axioms EM.RB_T120_c82.zeta_ne_zero_rect
