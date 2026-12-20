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

namespace RB_T120_c84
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

theorem pt0 : ((6819926909/10000000000) ≤ Real.cos (105/128) ∧ Real.cos (105/128) ≤ (681992691/1000000000)) ∧ ((7313589881/10000000000) ≤ Real.sin (105/128) ∧ Real.sin (105/128) ≤ (3656794941/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 69 128 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 68 128 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2672165247/10000000000) ≤ Real.cos (2663/2048) ∧ Real.cos (2663/2048) ≤ (20876291/78125000)) ∧ ((1204545641/1250000000) ≤ Real.sin (2663/2048) ∧ Real.sin (2663/2048) ≤ (9636365129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 69 128 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 68 128 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-697719391/10000000000) ≤ Real.cos (105/64) ∧ Real.cos (105/64) ≤ (-69771939/1000000000)) ∧ ((4987814843/5000000000) ≤ Real.sin (105/64) ∧ Real.sin (105/64) ≤ (9975629687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 69 128 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 68 128 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-3278140421/10000000000) ≤ Real.cos (3901/2048) ∧ Real.cos (3901/2048) ≤ (-163907021/500000000)) ∧ ((2361855671/2500000000) ≤ Real.sin (3901/2048) ∧ Real.sin (3901/2048) ≤ (1889484537/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 69 128 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 68 128 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-5225245083/10000000000) ≤ Real.cos (4343/2048) ∧ Real.cos (4343/2048) ≤ (-2612622541/5000000000)) ∧ ((1705248531/2000000000) ≤ Real.sin (4343/2048) ∧ Real.sin (4343/2048) ≤ (266445083/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 69 128 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 68 128 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-6686757089/10000000000) ≤ Real.cos (4717/2048) ∧ Real.cos (4717/2048) ≤ (-208961159/312500000)) ∧ ((148710833/200000000) ≤ Real.sin (4717/2048) ∧ Real.sin (4717/2048) ≤ (7435541651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 69 128 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 68 128 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3887338899/5000000000) ≤ Real.cos (5041/2048) ∧ Real.cos (5041/2048) ≤ (-7774677797/10000000000)) ∧ ((3144613853/5000000000) ≤ Real.sin (5041/2048) ∧ Real.sin (5041/2048) ≤ (6289227707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 69 128 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 68 128 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-8571906579/10000000000) ≤ Real.cos (2663/1024) ∧ Real.cos (2663/1024) ≤ (-4285953289/5000000000)) ∧ ((5149992001/10000000000) ≤ Real.sin (2663/1024) ∧ Real.sin (2663/1024) ≤ (2574996001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 69 128 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 68 128 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-4572562651/5000000000) ≤ Real.cos (5581/2048) ∧ Real.cos (5581/2048) ≤ (-9145125301/10000000000)) ∧ ((4045575757/10000000000) ≤ Real.sin (5581/2048) ∧ Real.sin (5581/2048) ≤ (2022787879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 69 128 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 68 128 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-954235921/1000000000) ≤ Real.cos (1453/512) ∧ Real.cos (1453/512) ≤ (-9542359209/10000000000)) ∧ ((598109713/2000000000) ≤ Real.sin (1453/512) ∧ Real.sin (1453/512) ≤ (1495274283/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (69/128) 69 128 (1151553/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 68 128 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9799323157/10000000000) ≤ Real.cos (6023/2048) ∧ Real.cos (6023/2048) ≤ (-2449830789/2500000000)) ∧ ((398661043/2000000000) ≤ Real.sin (6023/2048) ∧ Real.sin (6023/2048) ≤ (15572697/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (69/128) 69 128 (1098787/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 68 128 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4971963729/5000000000) ≤ Real.cos (6217/2048) ∧ Real.cos (6217/2048) ≤ (-9943927457/10000000000)) ∧ ((1057500221/10000000000) ≤ Real.sin (6217/2048) ∧ Real.sin (6217/2048) ≤ (528750111/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (69/128) 69 128 (4209539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 68 128 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9998369679/10000000000) ≤ Real.cos (6397/2048) ∧ Real.cos (6397/2048) ≤ (-4999184839/5000000000)) ∧ ((4514129/250000000) ≤ Real.sin (6397/2048) ∧ Real.sin (6397/2048) ≤ (180565161/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (69/128) 69 128 (252793/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 68 128 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9979854743/10000000000) ≤ Real.cos (1641/512) ∧ Real.cos (1641/512) ≤ (-4989927371/5000000000)) ∧ ((-634428347/10000000000) ≤ Real.sin (1641/512) ∧ Real.sin (1641/512) ≤ (-317214173/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (69/128) 69 128 (3897023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 68 128 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-2475489161/2500000000) ≤ Real.cos (6721/2048) ∧ Real.cos (6721/2048) ≤ (-9901956643/10000000000)) ∧ ((-1396873161/10000000000) ≤ Real.sin (6721/2048) ∧ Real.sin (6721/2048) ≤ (-34921829/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (69/128) 69 128 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 68 128 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-9776282443/10000000000) ≤ Real.cos (1717/512) ∧ Real.cos (1717/512) ≤ (-4888141221/5000000000)) ∧ ((-525850597/2500000000) ≤ Real.sin (1717/512) ∧ Real.sin (1717/512) ≤ (-2103402387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (69/128) 69 128 (3642761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (465537/2097152) :=
  rpow_hi 17 (by norm_num) (17/32) 68 128 (465537/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9612470573/10000000000) ≤ Real.cos (3503/1024) ∧ Real.cos (3503/1024) ≤ (-2403117643/2500000000)) ∧ ((-2756884019/10000000000) ≤ Real.sin (3503/1024) ∧ Real.sin (3503/1024) ≤ (-1378442009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (69/128) 69 128 (441529/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1806453/8388608) :=
  rpow_hi 18 (by norm_num) (17/32) 68 128 (1806453/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9416589131/10000000000) ≤ Real.cos (7137/2048) ∧ Real.cos (7137/2048) ≤ (-941658913/1000000000)) ∧ ((-134627481/400000000) ≤ Real.sin (7137/2048) ∧ Real.sin (7137/2048) ≤ (-210355439/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (69/128) 69 128 (3430769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (219413/1048576) :=
  rpow_hi 19 (by norm_num) (17/32) 68 128 (219413/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9193757099/10000000000) ≤ Real.cos (3631/1024) ∧ Real.cos (3631/1024) ≤ (-4596878549/5000000000)) ∧ ((-3933806099/10000000000) ≤ Real.sin (3631/1024) ∧ Real.sin (3631/1024) ≤ (-1966903049/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (69/128) 69 128 (3337207/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3416237/16777216) :=
  rpow_hi 20 (by norm_num) (17/32) 68 128 (3416237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-8951971419/10000000000) ≤ Real.cos (1845/512) ∧ Real.cos (1845/512) ≤ (-4475985709/5000000000)) ∧ ((-891340737/2000000000) ≤ Real.sin (1845/512) ∧ Real.sin (1845/512) ≤ (-1114175921/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (69/128) 69 128 (3250579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3328827/16777216) :=
  rpow_hi 21 (by norm_num) (17/32) 68 128 (3328827/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-271642843/312500000) ≤ Real.cos (7493/2048) ∧ Real.cos (7493/2048) ≤ (-347702839/400000000)) ∧ ((-2471801461/5000000000) ≤ Real.sin (7493/2048) ∧ Real.sin (7493/2048) ≤ (-4943602921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (69/128) 69 128 (3170077/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3247567/16777216) :=
  rpow_hi 22 (by norm_num) (17/32) 68 128 (3247567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-2105635841/2500000000) ≤ Real.cos (475/128) ∧ Real.cos (475/128) ≤ (-8422543363/10000000000)) ∧ ((-2695401793/5000000000) ≤ Real.sin (475/128) ∧ Real.sin (475/128) ≤ (-1078160717/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (69/128) 69 128 (1547509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3171775/16777216) :=
  rpow_hi 23 (by norm_num) (17/32) 68 128 (3171775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-4069025919/5000000000) ≤ Real.cos (963/256) ∧ Real.cos (963/256) ≤ (-8138051837/10000000000)) ∧ ((-5811377831/10000000000) ≤ Real.sin (963/256) ∧ Real.sin (963/256) ≤ (-581137783/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (69/128) 69 128 (3024819/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1550433/8388608) :=
  rpow_hi 24 (by norm_num) (17/32) 68 128 (1550433/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-7847733729/10000000000) ≤ Real.cos (7803/2048) ∧ Real.cos (7803/2048) ≤ (-245241679/312500000)) ∧ ((-247913131/400000000) ≤ Real.sin (7803/2048) ∧ Real.sin (7803/2048) ≤ (-3098914137/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (69/128) 69 128 (2958983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3034343/16777216) :=
  rpow_hi 25 (by norm_num) (17/32) 68 128 (3034343/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-1887974581/2500000000) ≤ Real.cos (3949/1024) ∧ Real.cos (3949/1024) ≤ (-7551898323/10000000000)) ∧ ((-3277530767/5000000000) ≤ Real.sin (3949/1024) ∧ Real.sin (3949/1024) ≤ (-6555061533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (69/128) 69 128 (362135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2971773/16777216) :=
  rpow_hi 26 (by norm_num) (17/32) 68 128 (2971773/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-362663771/500000000) ≤ Real.cos (7989/2048) ∧ Real.cos (7989/2048) ≤ (-7253275419/10000000000)) ∧ ((-6884039199/10000000000) ≤ Real.sin (7989/2048) ∧ Real.sin (7989/2048) ≤ (-3442019599/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (69/128) 69 128 (177421/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (182049/1048576) :=
  rpow_hi 27 (by norm_num) (17/32) 68 128 (182049/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-1390174599/2000000000) ≤ Real.cos (8077/2048) ∧ Real.cos (8077/2048) ≤ (-3475436497/5000000000)) ∧ ((-1797313353/2500000000) ≤ Real.sin (8077/2048) ∧ Real.sin (8077/2048) ≤ (-7189253411/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (69/128) 69 128 (1391813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (357131/2097152) :=
  rpow_hi 28 (by norm_num) (17/32) 68 128 (357131/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-3323295357/5000000000) ≤ Real.cos (4081/1024) ∧ Real.cos (4081/1024) ≤ (-6646590713/10000000000)) ∧ ((-3735733927/5000000000) ≤ Real.sin (4081/1024) ∧ Real.sin (4081/1024) ≤ (-7471467853/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (69/128) 69 128 (2731465/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (350535/2097152) :=
  rpow_hi 29 (by norm_num) (17/32) 68 128 (350535/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-6338417199/10000000000) ≤ Real.cos (8245/2048) ∧ Real.cos (8245/2048) ≤ (-3169208599/5000000000)) ∧ ((-3867313907/5000000000) ≤ Real.sin (8245/2048) ∧ Real.sin (8245/2048) ≤ (-7734627813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (167625/1048576) ≤ (((30:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (69/128) 69 128 (167625/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1377113/8388608) :=
  rpow_hi 30 (by norm_num) (17/32) 68 128 (1377113/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-754427357/1250000000) ≤ Real.cos (2081/512) ∧ Real.cos (2081/512) ≤ (-1207083771/2000000000)) ∧ ((-398665647/500000000) ≤ Real.sin (2081/512) ∧ Real.sin (2081/512) ≤ (-7973312939/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (1317505/8388608) ≤ (((31:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (69/128) 69 128 (1317505/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (338333/2097152) :=
  rpow_hi 31 (by norm_num) (17/32) 68 128 (338333/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-1432861579/2500000000) ≤ Real.cos (8401/2048) ∧ Real.cos (8401/2048) ≤ (-1146289263/2000000000)) ∧ ((-8194542277/10000000000) ≤ Real.sin (8401/2048) ∧ Real.sin (8401/2048) ≤ (-2048635569/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2590297/16777216) ≤ (((32:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 32 (by norm_num) (69/128) 69 128 (2590297/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2661395/16777216) :=
  rpow_hi 32 (by norm_num) (17/32) 68 128 (2661395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-2713788741/5000000000) ≤ Real.cos (2119/512) ∧ Real.cos (2119/512) ≤ (-5427577481/10000000000)) ∧ ((-524930809/625000000) ≤ Real.sin (2119/512) ∧ Real.sin (2119/512) ≤ (-8398892943/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (636921/4194304) ≤ (((33:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 33 (by norm_num) (69/128) 69 128 (636921/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((33:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1309121/8388608) :=
  rpow_hi 33 (by norm_num) (17/32) 68 128 (1309121/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-5129010929/10000000000) ≤ Real.cos (2137/512) ∧ Real.cos (2137/512) ≤ (-320563183/625000000)) ∧ ((-858447709/1000000000) ≤ Real.sin (2137/512) ∧ Real.sin (2137/512) ≤ (-8584477089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (2507013/16777216) ≤ (((34:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 34 (by norm_num) (69/128) 69 128 (2507013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((34:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1288523/8388608) :=
  rpow_hi 34 (by norm_num) (17/32) 68 128 (1288523/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-4832657617/10000000000) ≤ Real.cos (4309/1024) ∧ Real.cos (4309/1024) ≤ (-302041101/625000000)) ∧ ((-350189481/400000000) ≤ Real.sin (4309/1024) ∧ Real.sin (4309/1024) ≤ (-68396383/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (2468143/16777216) ≤ (((35:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 35 (by norm_num) (69/128) 69 128 (2468143/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((35:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (39651/262144) :=
  rpow_hi 35 (by norm_num) (17/32) 68 128 (39651/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-2269681383/5000000000) ≤ Real.cos (4343/1024) ∧ Real.cos (4343/1024) ≤ (-907872553/2000000000)) ∧ ((-8910341503/10000000000) ≤ Real.sin (4343/1024) ∧ Real.sin (4343/1024) ≤ (-4455170751/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (2430945/16777216) ≤ (((36:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 36 (by norm_num) (69/128) 69 128 (2430945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((36:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2499969/16777216) :=
  rpow_hi 36 (by norm_num) (17/32) 68 128 (2499969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-849097079/2000000000) ≤ Real.cos (8753/2048) ∧ Real.cos (8753/2048) ≤ (-2122742697/5000000000)) ∧ ((-9054051787/10000000000) ≤ Real.sin (8753/2048) ∧ Real.sin (8753/2048) ≤ (-4527025893/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (299413/2097152) ≤ (((37:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 37 (by norm_num) (69/128) 69 128 (299413/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((37:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (615961/4194304) :=
  rpow_hi 37 (by norm_num) (17/32) 68 128 (615961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-494504437/1250000000) ≤ Real.cos (4409/1024) ∧ Real.cos (4409/1024) ≤ (-791207099/2000000000)) ∧ ((-4592106901/5000000000) ≤ Real.sin (4409/1024) ∧ Real.sin (4409/1024) ≤ (-9184213801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (590279/4194304) ≤ (((38:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 38 (by norm_num) (69/128) 69 128 (590279/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((38:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2429183/16777216) :=
  rpow_hi 38 (by norm_num) (17/32) 68 128 (2429183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-919056891/2500000000) ≤ Real.cos (555/128) ∧ Real.cos (555/128) ≤ (-3676227563/10000000000)) ∧ ((-4649875023/5000000000) ≤ Real.sin (555/128) ∧ Real.sin (555/128) ≤ (-1859950009/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (2328285/16777216) ≤ (((39:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 39 (by norm_num) (69/128) 69 128 (2328285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((39:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (598973/4194304) :=
  rpow_hi 39 (by norm_num) (17/32) 68 128 (598973/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-424131337/1250000000) ≤ Real.cos (4471/1024) ∧ Real.cos (4471/1024) ≤ (-678610139/2000000000)) ∧ ((-1175845487/1250000000) ≤ Real.sin (4471/1024) ∧ Real.sin (4471/1024) ≤ (-1881352779/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (2296725/16777216) ≤ (((40:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 40 (by norm_num) (69/128) 69 128 (2296725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((40:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2363883/16777216) :=
  rpow_hi 40 (by norm_num) (17/32) 68 128 (2363883/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-194752831/625000000) ≤ Real.cos (4501/1024) ∧ Real.cos (4501/1024) ≤ (-623209059/2000000000)) ∧ ((-4751059401/5000000000) ≤ Real.sin (4501/1024) ∧ Real.sin (4501/1024) ≤ (-9502118801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (566589/4194304) ≤ (((41:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 41 (by norm_num) (69/128) 69 128 (566589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((41:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (583269/4194304) :=
  rpow_hi 41 (by norm_num) (17/32) 68 128 (583269/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-142286439/500000000) ≤ Real.cos (2265/512) ∧ Real.cos (2265/512) ≤ (-2845728779/10000000000)) ∧ ((-9586544097/10000000000) ≤ Real.sin (2265/512) ∧ Real.sin (2265/512) ≤ (-299579503/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (1118553/8388608) ≤ (((42:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 42 (by norm_num) (69/128) 69 128 (1118553/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((42:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2303399/16777216) :=
  rpow_hi 42 (by norm_num) (17/32) 68 128 (2303399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-2577848119/10000000000) ≤ Real.cos (9117/2048) ∧ Real.cos (9117/2048) ≤ (-1288924059/5000000000)) ∧ ((-193240471/200000000) ≤ Real.sin (9117/2048) ∧ Real.sin (9117/2048) ≤ (-9662023549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (2208909/16777216) ≤ (((43:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 43 (by norm_num) (69/128) 69 128 (2208909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((43:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (71087/524288) :=
  rpow_hi 43 (by norm_num) (17/32) 68 128 (71087/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-2312721441/10000000000) ≤ Real.cos (9173/2048) ∧ Real.cos (9173/2048) ≤ (-14454509/62500000)) ∧ ((-2432222743/2500000000) ≤ Real.sin (9173/2048) ∧ Real.sin (9173/2048) ≤ (-9728890971/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (2181703/16777216) ≤ (((44:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 44 (by norm_num) (69/128) 69 128 (2181703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((44:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2247171/16777216) :=
  rpow_hi 44 (by norm_num) (17/32) 68 128 (2247171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((6794889499/10000000000) ≤ Real.cos (1687/2048) ∧ Real.cos (1687/2048) ≤ (13589779/20000000)) ∧ ((1834214353/2500000000) ≤ Real.sin (1687/2048) ∧ Real.sin (1687/2048) ≤ (7336857413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((2620369131/10000000000) ≤ Real.cos (1337/1024) ∧ Real.cos (1337/1024) ≤ (655092283/2500000000)) ∧ ((9650578511/10000000000) ≤ Real.sin (1337/1024) ∧ Real.sin (1337/1024) ≤ (603161157/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((-765895339/10000000000) ≤ Real.cos (1687/1024) ∧ Real.cos (1687/1024) ≤ (-382947669/5000000000)) ∧ ((4985313539/5000000000) ≤ Real.sin (1687/1024) ∧ Real.sin (1687/1024) ≤ (9970627079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-167592381/500000000) ≤ Real.cos (3917/2048) ∧ Real.cos (3917/2048) ≤ (-3351847619/10000000000)) ∧ ((4710762081/5000000000) ≤ Real.sin (3917/2048) ∧ Real.sin (3917/2048) ≤ (9421524163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((-5295838729/10000000000) ≤ Real.cos (545/256) ∧ Real.cos (545/256) ≤ (-661979841/1250000000)) ∧ ((8482575797/10000000000) ≤ Real.sin (545/256) ∧ Real.sin (545/256) ≤ (4241287899/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-422215651/625000000) ≤ Real.cos (37/16) ∧ Real.cos (37/16) ≤ (-1351090083/2000000000)) ∧ ((7373187213/10000000000) ≤ Real.sin (37/16) ∧ Real.sin (37/16) ≤ (3686593607/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((-7835724339/10000000000) ≤ Real.cos (5061/2048) ∧ Real.cos (5061/2048) ≤ (-3917862169/5000000000)) ∧ ((6213004433/10000000000) ≤ Real.sin (5061/2048) ∧ Real.sin (5061/2048) ≤ (3106502217/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-2156065639/2500000000) ≤ Real.cos (5347/2048) ∧ Real.cos (5347/2048) ≤ (-1724852511/2000000000)) ∧ ((202473091/400000000) ≤ Real.sin (5347/2048) ∧ Real.sin (5347/2048) ≤ (1265456819/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-4594990679/5000000000) ≤ Real.cos (1401/512) ∧ Real.cos (1401/512) ≤ (-9189981357/10000000000)) ∧ ((1971309377/5000000000) ≤ Real.sin (1401/512) ∧ Real.sin (1401/512) ≤ (788523751/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-2394187171/2500000000) ≤ Real.cos (1459/512) ∧ Real.cos (1459/512) ≤ (-9576748683/10000000000)) ∧ ((143926063/500000000) ≤ Real.sin (1459/512) ∧ Real.sin (1459/512) ≤ (2878521261/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((-9822008809/10000000000) ≤ Real.cos (6047/2048) ∧ Real.cos (6047/2048) ≤ (-1227751101/1250000000)) ∧ ((939167579/5000000000) ≤ Real.sin (6047/2048) ∧ Real.sin (6047/2048) ≤ (1878335159/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-1991219041/2000000000) ≤ Real.cos (3121/1024) ∧ Real.cos (3121/1024) ≤ (-2489023801/2500000000)) ∧ ((468019307/5000000000) ≤ Real.sin (3121/1024) ∧ Real.sin (3121/1024) ≤ (187207723/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((-9999828861/10000000000) ≤ Real.cos (3211/1024) ∧ Real.cos (3211/1024) ≤ (-499991443/500000000)) ∧ ((58504327/10000000000) ≤ Real.sin (3211/1024) ∧ Real.sin (3211/1024) ≤ (7313041/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((-1246374559/1250000000) ≤ Real.cos (3295/1024) ∧ Real.cos (3295/1024) ≤ (-9970996471/10000000000)) ∧ ((-761071193/10000000000) ≤ Real.sin (3295/1024) ∧ Real.sin (3295/1024) ≤ (-95133899/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((-2470856359/2500000000) ≤ Real.cos (6747/2048) ∧ Real.cos (6747/2048) ≤ (-1976685087/2000000000)) ∧ ((-380616413/2500000000) ≤ Real.sin (6747/2048) ∧ Real.sin (6747/2048) ≤ (-1522465651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-4873851631/5000000000) ≤ Real.cos (6895/2048) ∧ Real.cos (6895/2048) ≤ (-9747703261/10000000000)) ∧ ((-174383/781250) ≤ Real.sin (6895/2048) ∧ Real.sin (6895/2048) ≤ (-2232102399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-1914776321/2000000000) ≤ Real.cos (3517/1024) ∧ Real.cos (3517/1024) ≤ (-2393470401/2500000000)) ∧ ((-2888042767/10000000000) ≤ Real.sin (3517/1024) ∧ Real.sin (3517/1024) ≤ (-1444021383/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((-374719521/400000000) ≤ Real.cos (3583/1024) ∧ Real.cos (3583/1024) ≤ (-1170998503/1250000000)) ∧ ((-3498685521/10000000000) ≤ Real.sin (3583/1024) ∧ Real.sin (3583/1024) ≤ (-43733569/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((-9139117033/10000000000) ≤ Real.cos (3645/1024) ∧ Real.cos (3645/1024) ≤ (-1142389629/1250000000)) ∧ ((-63423913/156250000) ≤ Real.sin (3645/1024) ∧ Real.sin (3645/1024) ≤ (-4059130431/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((-4443984221/5000000000) ≤ Real.cos (7409/2048) ∧ Real.cos (7409/2048) ≤ (-8887968441/10000000000)) ∧ ((-4583013963/10000000000) ≤ Real.sin (7409/2048) ∧ Real.sin (7409/2048) ≤ (-2291506981/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((-4310849833/5000000000) ≤ Real.cos (3761/1024) ∧ Real.cos (3761/1024) ≤ (-1724339933/2000000000)) ∧ ((-5066191359/10000000000) ≤ Real.sin (3761/1024) ∧ Real.sin (3761/1024) ≤ (-2533095679/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((-8339982533/10000000000) ≤ Real.cos (7631/2048) ∧ Real.cos (7631/2048) ≤ (-2084995633/2500000000)) ∧ ((-1379417707/2500000000) ≤ Real.sin (7631/2048) ∧ Real.sin (7631/2048) ≤ (-5517670827/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((-322082167/400000000) ≤ Real.cos (3867/1024) ∧ Real.cos (3867/1024) ≤ (-4026027087/5000000000)) ∧ ((-592995983/1000000000) ≤ Real.sin (3867/1024) ∧ Real.sin (3867/1024) ≤ (-5929959829/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-193902663/250000000) ≤ Real.cos (7833/2048) ∧ Real.cos (7833/2048) ≤ (-7756106519/10000000000)) ∧ ((-3156058129/5000000000) ≤ Real.sin (7833/2048) ∧ Real.sin (7833/2048) ≤ (-6312116257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((-7451814861/10000000000) ≤ Real.cos (7929/2048) ∧ Real.cos (7929/2048) ≤ (-372590743/500000000)) ∧ ((-1333723439/2000000000) ≤ Real.sin (7929/2048) ∧ Real.sin (7929/2048) ≤ (-3334308597/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((-1786207823/2500000000) ≤ Real.cos (8021/2048) ∧ Real.cos (8021/2048) ≤ (-7144831291/10000000000)) ∧ ((-6996526697/10000000000) ≤ Real.sin (8021/2048) ∧ Real.sin (8021/2048) ≤ (-874565837/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((-6837697003/10000000000) ≤ Real.cos (8109/2048) ∧ Real.cos (8109/2048) ≤ (-3418848501/5000000000)) ∧ ((-7296978807/10000000000) ≤ Real.sin (8109/2048) ∧ Real.sin (8109/2048) ≤ (-3648489403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((-3262671613/5000000000) ≤ Real.cos (8195/2048) ∧ Real.cos (8195/2048) ≤ (-261013729/400000000)) ∧ ((-947198961/1250000000) ≤ Real.sin (8195/2048) ∧ Real.sin (8195/2048) ≤ (-7577591687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((-6216794841/10000000000) ≤ Real.cos (8277/2048) ∧ Real.cos (8277/2048) ≤ (-155419871/250000000)) ∧ ((-1958179351/2500000000) ≤ Real.sin (8277/2048) ∧ Real.sin (8277/2048) ≤ (-7832717403/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((-5906164687/10000000000) ≤ Real.cos (8357/2048) ∧ Real.cos (8357/2048) ≤ (-2953082343/5000000000)) ∧ ((-8069524069/10000000000) ≤ Real.sin (8357/2048) ∧ Real.sin (8357/2048) ≤ (-2017381017/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((-699833379/1250000000) ≤ Real.cos (4217/1024) ∧ Real.cos (4217/1024) ≤ (-5598667031/10000000000)) ∧ ((-1035728363/1250000000) ≤ Real.sin (4217/1024) ∧ Real.sin (4217/1024) ≤ (-8285826903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((-5291545027/10000000000) ≤ Real.cos (8509/2048) ∧ Real.cos (8509/2048) ≤ (-2645772513/5000000000)) ∧ ((-8485254931/10000000000) ≤ Real.sin (8509/2048) ∧ Real.sin (8509/2048) ≤ (-848525493/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((-99715899/200000000) ≤ Real.cos (4291/1024) ∧ Real.cos (4291/1024) ≤ (-4985794949/10000000000)) ∧ ((-8668439809/10000000000) ≤ Real.sin (4291/1024) ∧ Real.sin (4291/1024) ≤ (-33861093/39062500)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((-2343328013/5000000000) ≤ Real.cos (2163/512) ∧ Real.cos (2163/512) ≤ (-187466241/400000000)) ∧ ((-441687829/500000000) ≤ Real.sin (2163/512) ∧ Real.sin (2163/512) ≤ (-8833756579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((-4386430961/10000000000) ≤ Real.cos (8721/2048) ∧ Real.cos (8721/2048) ≤ (-54830387/125000000)) ∧ ((-8986613569/10000000000) ≤ Real.sin (8721/2048) ∧ Real.sin (8721/2048) ≤ (-140415837/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((-2045070319/5000000000) ≤ Real.cos (2197/512) ∧ Real.cos (2197/512) ≤ (-4090140637/10000000000)) ∧ ((-4562640397/5000000000) ≤ Real.sin (2197/512) ∧ Real.sin (2197/512) ≤ (-9125280793/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((-475378131/1250000000) ≤ Real.cos (2213/512) ∧ Real.cos (2213/512) ≤ (-3803025047/10000000000)) ∧ ((-4624310773/5000000000) ≤ Real.sin (2213/512) ∧ Real.sin (2213/512) ≤ (-1849724309/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((-3512195869/10000000000) ≤ Real.cos (2229/512) ∧ Real.cos (2229/512) ≤ (-878048967/2500000000)) ∧ ((-374517247/400000000) ≤ Real.sin (2229/512) ∧ Real.sin (2229/512) ≤ (-4681465587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((-807950729/2500000000) ≤ Real.cos (8977/2048) ∧ Real.cos (8977/2048) ≤ (-646360583/2000000000)) ∧ ((-946337413/1000000000) ≤ Real.sin (8977/2048) ∧ Real.sin (8977/2048) ≤ (-9463374129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((-1476604223/5000000000) ≤ Real.cos (9037/2048) ∧ Real.cos (9037/2048) ≤ (-590641689/2000000000)) ∧ ((-9553981363/10000000000) ≤ Real.sin (9037/2048) ∧ Real.sin (9037/2048) ≤ (-4776990681/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((-2676784347/10000000000) ≤ Real.cos (1137/256) ∧ Real.cos (1137/256) ≤ (-1338392173/5000000000)) ∧ ((-481754153/500000000) ≤ Real.sin (1137/256) ∧ Real.sin (1137/256) ≤ (-9635083059/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((-2407618353/10000000000) ≤ Real.cos (9153/2048) ∧ Real.cos (9153/2048) ≤ (-150476147/625000000)) ∧ ((-1941168451/2000000000) ≤ Real.sin (9153/2048) ∧ Real.sin (9153/2048) ≤ (-4852921127/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((-2141357291/10000000000) ≤ Real.cos (9209/2048) ∧ Real.cos (9209/2048) ≤ (-214135729/1000000000)) ∧ ((-9768039157/10000000000) ≤ Real.sin (9209/2048) ∧ Real.sin (9209/2048) ≤ (-2442009789/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((-1878291407/10000000000) ≤ Real.cos (579/128) ∧ Real.cos (579/128) ≤ (-939145703/5000000000)) ∧ ((-1227752147/1250000000) ≤ Real.sin (579/128) ∧ Real.sin (579/128) ≤ (-392880687/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp173 : (2155433/16777216) ≤ (((45:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 45 (by norm_num) (69/128) 69 128 (2155433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((45:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1110251/8388608) :=
  rpow_hi 45 (by norm_num) (17/32) 68 128 (1110251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt175 : ((-1623507789/10000000000) ≤ Real.cos (9317/2048) ∧ Real.cos (9317/2048) ≤ (-405876947/2500000000)) ∧ ((-9867331071/10000000000) ≤ Real.sin (9317/2048) ∧ Real.sin (9317/2048) ≤ (-986733107/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp176 : (1065023/8388608) ≤ (((46:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 46 (by norm_num) (69/128) 69 128 (1065023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((46:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1097363/8388608) :=
  rpow_hi 46 (by norm_num) (17/32) 68 128 (1097363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt178 : ((-1367636939/10000000000) ≤ Real.cos (4685/1024) ∧ Real.cos (4685/1024) ≤ (-683818469/5000000000)) ∧ ((-9906037009/10000000000) ≤ Real.sin (4685/1024) ∧ Real.sin (4685/1024) ≤ (-619127313/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp179 : (2105495/16777216) ≤ (((47:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 47 (by norm_num) (69/128) 69 128 (2105495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((47:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1084897/8388608) :=
  rpow_hi 47 (by norm_num) (17/32) 68 128 (1084897/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 70 128 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 69 128 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 70 128 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 69 128 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 70 128 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 69 128 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 70 128 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 69 128 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 70 128 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 69 128 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 70 128 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 69 128 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 70 128 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((14:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4044693/16777216) :=
  rpow_hi 14 (by norm_num) (69/128) 69 128 (4044693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 70 128 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((15:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (974257/4194304) :=
  rpow_hi 15 (by norm_num) (69/128) 69 128 (974257/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 70 128 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((16:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 16 (by norm_num) (69/128) 69 128 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (35/64) 70 128 (3563017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((17:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1821383/8388608) :=
  rpow_hi 17 (by norm_num) (69/128) 69 128 (1821383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (35/64) 70 128 (3453365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((18:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3532237/16777216) :=
  rpow_hi 18 (by norm_num) (69/128) 69 128 (3532237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (35/64) 70 128 (1676375/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((19:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1715387/8388608) :=
  rpow_hi 19 (by norm_num) (69/128) 69 128 (1715387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (35/64) 70 128 (3260009/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((20:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (834303/4194304) :=
  rpow_hi 20 (by norm_num) (69/128) 69 128 (834303/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (35/64) 70 128 (3174175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((21:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (406323/2097152) :=
  rpow_hi 21 (by norm_num) (69/128) 69 128 (406323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (35/64) 70 128 (3094441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((22:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1585041/8388608) :=
  rpow_hi 22 (by norm_num) (69/128) 69 128 (1585041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (35/64) 70 128 (3020123/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((23:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3095023/16777216) :=
  rpow_hi 23 (by norm_num) (69/128) 69 128 (3095023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (35/64) 70 128 (1475321/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((24:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (378103/2097152) :=
  rpow_hi 24 (by norm_num) (69/128) 69 128 (378103/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (721375/4194304) ≤ (((25:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (35/64) 70 128 (721375/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((25:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (739747/4194304) :=
  rpow_hi 25 (by norm_num) (69/128) 69 128 (739747/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (706067/4194304) ≤ (((26:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 26 (by norm_num) (35/64) 70 128 (706067/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((26:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2897085/16777216) :=
  rpow_hi 26 (by norm_num) (69/128) 69 128 (2897085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (2766575/16777216) ≤ (((27:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 27 (by norm_num) (35/64) 70 128 (2766575/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((27:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2838741/16777216) :=
  rpow_hi 27 (by norm_num) (69/128) 69 128 (2838741/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (2712095/16777216) ≤ (((28:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 28 (by norm_num) (35/64) 70 128 (2712095/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((28:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2783631/16777216) :=
  rpow_hi 28 (by norm_num) (69/128) 69 128 (2783631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (2660545/16777216) ≤ (((29:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 29 (by norm_num) (35/64) 70 128 (2660545/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((29:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1365735/8388608) :=
  rpow_hi 29 (by norm_num) (69/128) 69 128 (1365735/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt237 : ((677336567/1000000000) ≤ Real.cos (1693/2048) ∧ Real.cos (1693/2048) ≤ (6773365671/10000000000)) ∧ ((2298979/3125000) ≤ Real.sin (1693/2048) ∧ Real.sin (1693/2048) ≤ (7356732801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((643304029/2500000000) ≤ Real.cos (671/512) ∧ Real.cos (671/512) ≤ (2573216117/10000000000)) ∧ ((2415814547/2500000000) ≤ Real.sin (671/512) ∧ Real.sin (671/512) ≤ (9663258189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-414584799/5000000000) ≤ Real.cos (3387/2048) ∧ Real.cos (3387/2048) ≤ (-829169597/10000000000)) ∧ ((9965564599/10000000000) ≤ Real.sin (3387/2048) ∧ Real.sin (3387/2048) ≤ (49827823/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((-855190601/2500000000) ≤ Real.cos (983/512) ∧ Real.cos (983/512) ≤ (-3420762403/10000000000)) ∧ ((2349180503/2500000000) ≤ Real.sin (983/512) ∧ Real.sin (983/512) ≤ (9396722013/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((-2685093557/5000000000) ≤ Real.cos (2189/1024) ∧ Real.cos (2189/1024) ≤ (-5370187113/10000000000)) ∧ ((8435703311/10000000000) ≤ Real.sin (2189/1024) ∧ Real.sin (2189/1024) ≤ (527231457/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((-1363998413/2000000000) ≤ Real.cos (2377/1024) ∧ Real.cos (2377/1024) ≤ (-13320297/19531250)) ∧ ((7313529123/10000000000) ≤ Real.sin (2377/1024) ∧ Real.sin (2377/1024) ≤ (1828382281/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((-1578605297/2000000000) ≤ Real.cos (635/256) ∧ Real.cos (635/256) ≤ (-1973256621/2500000000)) ∧ ((1535010849/2500000000) ≤ Real.sin (635/256) ∧ Real.sin (635/256) ≤ (6140043397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((-1735142353/2000000000) ≤ Real.cos (671/256) ∧ Real.cos (671/256) ≤ (-2168927941/2500000000)) ∧ ((248656517/500000000) ≤ Real.sin (671/256) ∧ Real.sin (671/256) ≤ (4973130341/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((-4615901331/5000000000) ≤ Real.cos (2813/1024) ∧ Real.cos (2813/1024) ≤ (-9231802661/10000000000)) ∧ ((3843672673/10000000000) ≤ Real.sin (2813/1024) ∧ Real.sin (2813/1024) ≤ (1921836337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((-2402117807/2500000000) ≤ Real.cos (5859/2048) ∧ Real.cos (5859/2048) ≤ (-9608471227/10000000000)) ∧ ((2770790621/10000000000) ≤ Real.sin (5859/2048) ∧ Real.sin (5859/2048) ≤ (1385395311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((-9843345629/10000000000) ≤ Real.cos (6071/2048) ∧ Real.cos (6071/2048) ≤ (-2460836407/2500000000)) ∧ ((1763107153/10000000000) ≤ Real.sin (6071/2048) ∧ Real.sin (6071/2048) ≤ (881553577/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((-2491694849/2500000000) ≤ Real.cos (6267/2048) ∧ Real.cos (6267/2048) ≤ (-1993355879/2000000000)) ∧ ((101804691/1250000000) ≤ Real.sin (6267/2048) ∧ Real.sin (6267/2048) ≤ (814437529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((-4999882871/5000000000) ≤ Real.cos (403/128) ∧ Real.cos (403/128) ≤ (-9999765741/10000000000)) ∧ ((-6844793/1000000000) ≤ Real.sin (403/128) ∧ Real.sin (403/128) ≤ (-68447929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((-2490132797/2500000000) ≤ Real.cos (827/256) ∧ Real.cos (827/256) ≤ (-9960531187/10000000000)) ∧ ((-887591379/10000000000) ≤ Real.sin (827/256) ∧ Real.sin (827/256) ≤ (-443795689/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((-2465623889/2500000000) ≤ Real.cos (3387/1024) ∧ Real.cos (3387/1024) ≤ (-1972499111/2000000000)) ∧ ((-1652628637/10000000000) ≤ Real.sin (3387/1024) ∧ Real.sin (3387/1024) ≤ (-413157159/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((-1943485977/2000000000) ≤ Real.cos (3461/1024) ∧ Real.cos (3461/1024) ≤ (-2429357471/2500000000)) ∧ ((-1180207231/5000000000) ≤ Real.sin (3461/1024) ∧ Real.sin (3461/1024) ≤ (-2360414461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt253 : ((-4766751557/5000000000) ≤ Real.cos (3531/1024) ∧ Real.cos (3531/1024) ≤ (-9533503113/10000000000)) ∧ ((-3018661689/10000000000) ≤ Real.sin (3531/1024) ∧ Real.sin (3531/1024) ≤ (-377332711/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt254 : ((-1863856081/2000000000) ≤ Real.cos (3597/1024) ∧ Real.cos (3597/1024) ≤ (-2329820101/2500000000)) ∧ ((-362643251/1000000000) ≤ Real.sin (3597/1024) ∧ Real.sin (3597/1024) ≤ (-3626432509/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt255 : ((-4540362403/5000000000) ≤ Real.cos (7319/2048) ∧ Real.cos (7319/2048) ≤ (-1816144961/2000000000)) ∧ ((-1047032623/2500000000) ≤ Real.sin (7319/2048) ∧ Real.sin (7319/2048) ≤ (-4188130491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt256 : ((-1102772921/1250000000) ≤ Real.cos (3719/1024) ∧ Real.cos (3719/1024) ≤ (-8822183367/10000000000)) ∧ ((-4708405317/10000000000) ≤ Real.sin (3719/1024) ∧ Real.sin (3719/1024) ≤ (-1177101329/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((-8546565541/10000000000) ≤ Real.cos (59/16) ∧ Real.cos (59/16) ≤ (-427328277/500000000)) ∧ ((-5191937737/10000000000) ≤ Real.sin (59/16) ∧ Real.sin (59/16) ≤ (-648992217/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((-41291327/50000000) ≤ Real.cos (7661/2048) ∧ Real.cos (7661/2048) ≤ (-8258265399/10000000000)) ∧ ((-5639242201/10000000000) ≤ Real.sin (7661/2048) ∧ Real.sin (7661/2048) ≤ (-28196211/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((-7961375041/10000000000) ≤ Real.cos (7765/2048) ∧ Real.cos (7765/2048) ≤ (-24879297/31250000)) ∧ ((-6051157531/10000000000) ≤ Real.sin (7765/2048) ∧ Real.sin (7765/2048) ≤ (-605115753/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((-7659676917/10000000000) ≤ Real.cos (983/256) ∧ Real.cos (983/256) ≤ (-1914919229/2500000000)) ∧ ((-257151627/400000000) ≤ Real.sin (983/256) ∧ Real.sin (983/256) ≤ (-3214395337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((-1837506017/2500000000) ≤ Real.cos (995/256) ∧ Real.cos (995/256) ≤ (-7350024067/10000000000)) ∧ ((-6780644971/10000000000) ≤ Real.sin (995/256) ∧ Real.sin (995/256) ≤ (-678064497/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((-3519056191/5000000000) ≤ Real.cos (2013/512) ∧ Real.cos (2013/512) ≤ (-7038112381/10000000000)) ∧ ((-7103870361/10000000000) ≤ Real.sin (2013/512) ∧ Real.sin (2013/512) ≤ (-177596759/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((-3361425843/5000000000) ≤ Real.cos (8141/2048) ∧ Real.cos (8141/2048) ≤ (-1344570337/2000000000)) ∧ ((-7402922749/10000000000) ≤ Real.sin (8141/2048) ∧ Real.sin (8141/2048) ≤ (-1850730687/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt264 : ((-6406151639/10000000000) ≤ Real.cos (8227/2048) ∧ Real.cos (8227/2048) ≤ (-3203075819/5000000000)) ∧ ((-7678621047/10000000000) ≤ Real.sin (8227/2048) ∧ Real.sin (8227/2048) ≤ (-3839310523/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt265 : ((-6089782483/10000000000) ≤ Real.cos (4155/1024) ∧ Real.cos (4155/1024) ≤ (-3044891241/5000000000)) ∧ ((-396593461/500000000) ≤ Real.sin (4155/1024) ∧ Real.sin (4155/1024) ≤ (-7931869219/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt266 : ((-5775377087/10000000000) ≤ Real.cos (4195/1024) ∧ Real.cos (4195/1024) ≤ (-2887688543/5000000000)) ∧ ((-816364009/1000000000) ≤ Real.sin (4195/1024) ∧ Real.sin (4195/1024) ≤ (-8163640089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt267 : ((-5464434153/10000000000) ≤ Real.cos (8467/2048) ∧ Real.cos (8467/2048) ≤ (-683054269/1250000000)) ∧ ((-8374960263/10000000000) ≤ Real.sin (8467/2048) ∧ Real.sin (8467/2048) ≤ (-4187480131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((-2574976909/5000000000) ≤ Real.cos (8543/2048) ∧ Real.cos (8543/2048) ≤ (-5149953817/10000000000)) ∧ ((-8571929519/10000000000) ≤ Real.sin (8543/2048) ∧ Real.sin (8543/2048) ≤ (-4285964759/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt269 : ((-4841204859/10000000000) ≤ Real.cos (1077/256) ∧ Real.cos (1077/256) ≤ (-2420602429/5000000000)) ∧ ((-8750013459/10000000000) ≤ Real.sin (1077/256) ∧ Real.sin (1077/256) ≤ (-4375006729/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((-169465661/400000000) ≤ Real.cos (8755/2048) ∧ Real.cos (8755/2048) ≤ (-1059160381/2500000000)) ∧ ((-9058193451/10000000000) ≤ Real.sin (8755/2048) ∧ Real.sin (8755/2048) ≤ (-181163869/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((-787618009/2000000000) ≤ Real.cos (4411/1024) ∧ Real.cos (4411/1024) ≤ (-984522511/2500000000)) ∧ ((-287247591/312500000) ≤ Real.sin (4411/1024) ∧ Real.sin (4411/1024) ≤ (-9191922911/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt272 : ((-3644419897/10000000000) ≤ Real.cos (8887/2048) ∧ Real.cos (8887/2048) ≤ (-455552487/1250000000)) ∧ ((-931226093/1000000000) ≤ Real.sin (8887/2048) ∧ Real.sin (8887/2048) ≤ (-9312260929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt273 : ((-837919937/2500000000) ≤ Real.cos (8951/2048) ∧ Real.cos (8951/2048) ≤ (-3351679747/10000000000)) ∧ ((-2355395971/2500000000) ≤ Real.sin (8951/2048) ∧ Real.sin (8951/2048) ≤ (-9421583883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt274 : ((-191560239/625000000) ≤ Real.cos (9013/2048) ∧ Real.cos (9013/2048) ≤ (-3064963823/10000000000)) ∧ ((-9518718231/10000000000) ≤ Real.sin (9013/2048) ∧ Real.sin (9013/2048) ≤ (-951871823/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt275 : ((-2784819771/10000000000) ≤ Real.cos (9073/2048) ∧ Real.cos (9073/2048) ≤ (-278481977/1000000000)) ∧ ((-192088291/200000000) ≤ Real.sin (9073/2048) ∧ Real.sin (9073/2048) ≤ (-9604414549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt276 : ((-501402567/2000000000) ≤ Real.cos (2283/512) ∧ Real.cos (2283/512) ≤ (-1253506417/5000000000)) ∧ ((-193612899/200000000) ≤ Real.sin (2283/512) ∧ Real.sin (2283/512) ≤ (-9680644949/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt277 : ((-89465787/400000000) ≤ Real.cos (9189/2048) ∧ Real.cos (9189/2048) ≤ (-1118322337/5000000000)) ∧ ((-1218332753/1250000000) ≤ Real.sin (9189/2048) ∧ Real.sin (9189/2048) ≤ (-9746662023/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt278 : ((-245568009/1250000000) ≤ Real.cos (4623/1024) ∧ Real.cos (4623/1024) ≤ (-1964544071/10000000000)) ∧ ((-9805129607/10000000000) ≤ Real.sin (4623/1024) ∧ Real.sin (4623/1024) ≤ (-4902564803/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt279 : ((-1705357473/10000000000) ≤ Real.cos (2325/512) ∧ Real.cos (2325/512) ≤ (-53292421/312500000)) ∧ ((-9853514901/10000000000) ≤ Real.sin (2325/512) ∧ Real.sin (2325/512) ≤ (-98535149/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt280 : ((-1444985329/10000000000) ≤ Real.cos (4677/1024) ∧ Real.cos (4677/1024) ≤ (-90311583/625000000)) ∧ ((-9895050147/10000000000) ≤ Real.sin (4677/1024) ∧ Real.sin (4677/1024) ≤ (-4947525073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt281 : ((6748181071/10000000000) ≤ Real.cos (425/512) ∧ Real.cos (425/512) ≤ (421761317/625000000)) ∧ ((1475968187/2000000000) ≤ Real.sin (425/512) ∧ Real.sin (425/512) ≤ (922480117/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt282 : ((2521276983/10000000000) ≤ Real.cos (2695/2048) ∧ Real.cos (2695/2048) ≤ (315159623/1250000000)) ∧ ((9676939721/10000000000) ≤ Real.sin (2695/2048) ∧ Real.sin (2695/2048) ≤ (4838469861/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt283 : ((-446205223/5000000000) ≤ Real.cos (425/256) ∧ Real.cos (425/256) ≤ (-178482089/2000000000)) ∧ ((9960100581/10000000000) ≤ Real.sin (425/256) ∧ Real.sin (425/256) ≤ (4980050291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt284 : ((-698813831/2000000000) ≤ Real.cos (987/512) ∧ Real.cos (987/512) ≤ (-1747034577/5000000000)) ∧ ((4684855407/5000000000) ≤ Real.sin (987/512) ∧ Real.sin (987/512) ≤ (1873942163/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt285 : ((-1360006057/2500000000) ≤ Real.cos (4395/2048) ∧ Real.cos (4395/2048) ≤ (-5440024227/10000000000)) ∧ ((4195418227/5000000000) ≤ Real.sin (4395/2048) ∧ Real.sin (4395/2048) ≤ (1678167291/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt286 : ((-6887547723/10000000000) ≤ Real.cos (4773/2048) ∧ Real.cos (4773/2048) ≤ (-3443773861/5000000000)) ∧ ((7249943887/10000000000) ≤ Real.sin (4773/2048) ∧ Real.sin (4773/2048) ≤ (453121493/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt287 : ((-248519079/312500000) ≤ Real.cos (1275/512) ∧ Real.cos (1275/512) ≤ (-7952610527/10000000000)) ∧ ((6062671507/10000000000) ≤ Real.sin (1275/512) ∧ Real.sin (1275/512) ≤ (1515667877/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt288 : ((-4363124397/5000000000) ≤ Real.cos (5389/2048) ∧ Real.cos (5389/2048) ≤ (-8726248793/10000000000)) ∧ ((4883910523/10000000000) ≤ Real.sin (5389/2048) ∧ Real.sin (5389/2048) ≤ (1220977631/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt289 : ((-370902347/400000000) ≤ Real.cos (353/128) ∧ Real.cos (353/128) ≤ (-4636279337/5000000000)) ∧ ((1872141529/5000000000) ≤ Real.sin (353/128) ∧ Real.sin (353/128) ≤ (3744283059/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt290 : ((-9638981931/10000000000) ≤ Real.cos (2941/1024) ∧ Real.cos (2941/1024) ≤ (-963898193/1000000000)) ∧ ((106508421/400000000) ≤ Real.sin (2941/1024) ∧ Real.sin (2941/1024) ≤ (1331355263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt291 : ((-9863330687/10000000000) ≤ Real.cos (6095/2048) ∧ Real.cos (6095/2048) ≤ (-4931665343/5000000000)) ∧ ((65905481/400000000) ≤ Real.sin (6095/2048) ∧ Real.sin (6095/2048) ≤ (823818513/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt292 : ((-997563901/1000000000) ≤ Real.cos (6291/2048) ∧ Real.cos (6291/2048) ≤ (-9975639009/10000000000)) ∧ ((348793041/5000000000) ≤ Real.sin (6291/2048) ∧ Real.sin (6291/2048) ≤ (697586083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt293 : ((-1999637037/2000000000) ≤ Real.cos (6473/2048) ∧ Real.cos (6473/2048) ≤ (-312443287/312500000)) ∧ ((-47626813/2500000000) ≤ Real.sin (6473/2048) ∧ Real.sin (6473/2048) ≤ (-190507251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt294 : ((-4974230289/5000000000) ≤ Real.cos (3321/1024) ∧ Real.cos (3321/1024) ≤ (-9948460577/10000000000)) ∧ ((-7921629/78125000) ≤ Real.sin (3321/1024) ∧ Real.sin (3321/1024) ≤ (-1013968511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt295 : ((-9839851529/10000000000) ≤ Real.cos (6801/2048) ∧ Real.cos (6801/2048) ≤ (-1229981441/1250000000)) ∧ ((-445626097/2500000000) ≤ Real.sin (6801/2048) ∧ Real.sin (6801/2048) ≤ (-1782504387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt296 : ((-4842733787/5000000000) ≤ Real.cos (6949/2048) ∧ Real.cos (6949/2048) ≤ (-9685467573/10000000000)) ∧ ((-1244158137/5000000000) ≤ Real.sin (6949/2048) ∧ Real.sin (6949/2048) ≤ (-2488316273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt297 : ((-4745671323/5000000000) ≤ Real.cos (3545/1024) ∧ Real.cos (3545/1024) ≤ (-1898268529/2000000000)) ∧ ((-3148716371/10000000000) ≤ Real.sin (3545/1024) ∧ Real.sin (3545/1024) ≤ (-314871637/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt298 : ((-185376617/200000000) ≤ Real.cos (3611/1024) ∧ Real.cos (3611/1024) ≤ (-9268830849/10000000000)) ∧ ((-469187707/1250000000) ≤ Real.sin (3611/1024) ∧ Real.sin (3611/1024) ≤ (-750700331/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt299 : ((-9020511833/10000000000) ≤ Real.cos (1837/512) ∧ Real.cos (1837/512) ≤ (-1127563979/1250000000)) ∧ ((-4316290803/10000000000) ≤ Real.sin (1837/512) ∧ Real.sin (1837/512) ≤ (-2158145401/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt300 : ((-8752268553/10000000000) ≤ Real.cos (1867/512) ∧ Real.cos (1867/512) ≤ (-1094033569/1250000000)) ∧ ((-4837126749/10000000000) ≤ Real.sin (1867/512) ∧ Real.sin (1867/512) ≤ (-1209281687/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt301 : ((-1693919511/2000000000) ≤ Real.cos (3791/1024) ∧ Real.cos (3791/1024) ≤ (-4234798777/5000000000)) ∧ ((-5316570067/10000000000) ≤ Real.sin (3791/1024) ∧ Real.sin (3791/1024) ≤ (-2658285033/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt302 : ((-8174776267/10000000000) ≤ Real.cos (7691/2048) ∧ Real.cos (7691/2048) ≤ (-4087388133/5000000000)) ∧ ((-1151920709/2000000000) ≤ Real.sin (7691/2048) ∧ Real.sin (7691/2048) ≤ (-719950443/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt303 : ((-7871884061/10000000000) ≤ Real.cos (7795/2048) ∧ Real.cos (7795/2048) ≤ (-393594203/500000000)) ∧ ((-3083562929/5000000000) ≤ Real.sin (7795/2048) ∧ Real.sin (7795/2048) ≤ (-6167125857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt304 : ((-189037309/250000000) ≤ Real.cos (7895/2048) ∧ Real.cos (7895/2048) ≤ (-7561492359/10000000000)) ∧ ((-3271996077/5000000000) ≤ Real.sin (7895/2048) ∧ Real.sin (7895/2048) ≤ (-6543992153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt305 : ((-1811637317/2500000000) ≤ Real.cos (7991/2048) ∧ Real.cos (7991/2048) ≤ (-7246549267/10000000000)) ∧ ((-6891119193/10000000000) ≤ Real.sin (7991/2048) ∧ Real.sin (7991/2048) ≤ (-861389899/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt306 : ((-6926259797/10000000000) ≤ Real.cos (2021/512) ∧ Real.cos (2021/512) ≤ (-1731564949/2500000000)) ∧ ((-3606484619/5000000000) ≤ Real.sin (2021/512) ∧ Real.sin (2021/512) ≤ (-7212969237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt307 : ((-165159127/250000000) ≤ Real.cos (8173/2048) ∧ Real.cos (8173/2048) ≤ (-6606365079/10000000000)) ∧ ((-3753529687/5000000000) ≤ Real.sin (8173/2048) ∧ Real.sin (8173/2048) ≤ (-7507059373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt308 : ((-3142698041/5000000000) ≤ Real.cos (8259/2048) ∧ Real.cos (8259/2048) ≤ (-6285396081/10000000000)) ∧ ((-7777775781/10000000000) ≤ Real.sin (8259/2048) ∧ Real.sin (8259/2048) ≤ (-388888789/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt309 : ((-5965108703/10000000000) ≤ Real.cos (4171/1024) ∧ Real.cos (4171/1024) ≤ (-2982554351/5000000000)) ∧ ((-8026049973/10000000000) ≤ Real.sin (4171/1024) ∧ Real.sin (4171/1024) ≤ (-2006512493/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt310 : ((-2821545007/5000000000) ≤ Real.cos (8423/2048) ∧ Real.cos (8423/2048) ≤ (-5643090013/10000000000)) ∧ ((-4127818283/5000000000) ≤ Real.sin (8423/2048) ∧ Real.sin (8423/2048) ≤ (-1651127313/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt311 : ((-5324650099/10000000000) ≤ Real.cos (8501/2048) ∧ Real.cos (8501/2048) ≤ (-2662325049/5000000000)) ∧ ((-2116130037/2500000000) ≤ Real.sin (8501/2048) ∧ Real.sin (8501/2048) ≤ (-8464520147/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt312 : ((-5011169337/10000000000) ≤ Real.cos (67/16) ∧ Real.cos (67/16) ≤ (-626396167/1250000000)) ∧ ((-270431119/312500000) ≤ Real.sin (67/16) ∧ Real.sin (67/16) ≤ (-8653795807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt313 : ((-2349795533/5000000000) ≤ Real.cos (8649/2048) ∧ Real.cos (8649/2048) ≤ (-939918213/2000000000)) ∧ ((-4413440943/5000000000) ≤ Real.sin (8649/2048) ∧ Real.sin (8649/2048) ≤ (-1765376377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt314 : ((-2040613641/5000000000) ≤ Real.cos (4395/1024) ∧ Real.cos (4395/1024) ≤ (-4081227281/10000000000)) ∧ ((-28528971/31250000) ≤ Real.sin (4395/1024) ∧ Real.sin (4395/1024) ≤ (-9129270719/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt315 : ((-1890217047/5000000000) ≤ Real.cos (8857/2048) ∧ Real.cos (8857/2048) ≤ (-3780434093/10000000000)) ∧ ((-9257878703/10000000000) ≤ Real.sin (8857/2048) ∧ Real.sin (8857/2048) ≤ (-4628939351/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt316 : ((-3484750373/10000000000) ≤ Real.cos (4461/1024) ∧ Real.cos (4461/1024) ≤ (-871187593/2500000000)) ∧ ((-1171647577/1250000000) ≤ Real.sin (4461/1024) ∧ Real.sin (4461/1024) ≤ (-1874636123/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt317 : ((-3190184751/10000000000) ≤ Real.cos (4493/1024) ∧ Real.cos (4493/1024) ≤ (-12760739/40000000)) ∧ ((-1895496993/2000000000) ≤ Real.sin (4493/1024) ∧ Real.sin (4493/1024) ≤ (-2369371241/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt318 : ((-580370153/2000000000) ≤ Real.cos (1131/256) ∧ Real.cos (1131/256) ≤ (-725462691/2500000000)) ∧ ((-9569705437/10000000000) ≤ Real.sin (1131/256) ∧ Real.sin (1131/256) ≤ (-2392426359/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt319 : ((-653892659/2500000000) ≤ Real.cos (9109/2048) ∧ Real.cos (9109/2048) ≤ (-523114127/2000000000)) ∧ ((-9651880141/10000000000) ≤ Real.sin (9109/2048) ∧ Real.sin (9109/2048) ≤ (-482594007/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt320 : ((-23364667/100000000) ≤ Real.cos (573/128) ∧ Real.cos (573/128) ≤ (-2336466699/10000000000)) ∧ ((-9723215691/10000000000) ≤ Real.sin (573/128) ∧ Real.sin (573/128) ≤ (-972321569/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt321 : ((-258122489/1250000000) ≤ Real.cos (9225/2048) ∧ Real.cos (9225/2048) ≤ (-2064979911/10000000000)) ∧ ((-1956894049/2000000000) ≤ Real.sin (9225/2048) ∧ Real.sin (9225/2048) ≤ (-2446117561/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt322 : ((-1791893649/10000000000) ≤ Real.cos (4641/1024) ∧ Real.cos (4641/1024) ≤ (-111993353/625000000)) ∧ ((-9838146023/10000000000) ≤ Real.sin (4641/1024) ∧ Real.sin (4641/1024) ≤ (-4919073011/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt323 : ((-1527071251/10000000000) ≤ Real.cos (9337/2048) ∧ Real.cos (9337/2048) ≤ (-1221657/8000000)) ∧ ((-7720871/7812500) ≤ Real.sin (9337/2048) ∧ Real.sin (9337/2048) ≤ (-9882714879/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt324 : ((-632995623/5000000000) ≤ Real.cos (9391/2048) ∧ Real.cos (9391/2048) ≤ (-253198249/2000000000)) ∧ ((-1983907923/2000000000) ≤ Real.sin (9391/2048) ∧ Real.sin (9391/2048) ≤ (-4959769807/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp325 : (2611673/16777216) ≤ (((30:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 30 (by norm_num) (35/64) 70 128 (2611673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp326 : (((30:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2682005/16777216) :=
  rpow_hi 30 (by norm_num) (69/128) 69 128 (2682005/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp327 : (1282629/8388608) ≤ (((31:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 31 (by norm_num) (35/64) 70 128 (1282629/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (((31:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2635015/16777216) :=
  rpow_hi 31 (by norm_num) (69/128) 69 128 (2635015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp329 : (2521103/16777216) ≤ (((32:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 32 (by norm_num) (35/64) 70 128 (2521103/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp330 : (((32:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1295151/8388608) :=
  rpow_hi 32 (by norm_num) (69/128) 69 128 (1295151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (189/160) ≤ t) (h4 : t ≤ (759/640)) : ZC σ t := by
  refine ⟨44, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (759/640) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (858359/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (861961/1048576) := imul_nn (858359/1048576) (861961/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (105/128) (1801/1048576) (by norm_num) hx2
  have hc2 : (1361471053/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3416244247/5000000000) := cos_encl2 _ (105/128) (isub (1361471053/2000000000) (3416244247/5000000000) (imul_nn (6819916849/10000000000) (681992691/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-785099/625000000) (785099/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (114091647/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7325303567/10000000000) := sin_encl2 _ (105/128) (iadd (114091647/156250000) (7325303567/10000000000) (imul_nn (7313579093/10000000000) (3656794941/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2342737/2000000000) (2342737/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4684943191/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1181943797/2500000000) := imul_nn (4684943191/10000000000) (1181943797/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (5025273883/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2534390543/5000000000) := imul_nn (5025273883/10000000000) (2534390543/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14684943191/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3681943797/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5025273883/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2534390543/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1360737/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1366175/1048576) := imul_nn (1360737/1048576) (1366175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2663/2048) (2719/1048576) (by norm_num) hx3
  have hc3 : (1323584389/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2697152733/10000000000) := cos_encl2 _ (2663/2048) (isub (1323584389/5000000000) (2697152733/10000000000) (imul_nn (2672156263/10000000000) (20876291/78125000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4997497/2000000000) (4997497/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4814701849/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4821647081/5000000000) := sin_encl2 _ (2663/2048) (iadd (4814701849/5000000000) (4821647081/5000000000) (imul_nn (9636332731/10000000000) (9636365129/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6929033/10000000000) (6929033/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1464142397/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1504648299/10000000000) := imul_nn (1464142397/10000000000) (1504648299/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5325998981/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5379660549/10000000000) := imul_nn (5325998981/10000000000) (5379660549/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4037271397/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16232423487/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (323477277/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2089688327/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1716719/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1723921/1048576) := imul_nn (1716719/1048576) (1723921/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (105/64) (3601/1048576) (by norm_num) hx4
  have hc4 : (-91497189/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-331728577/5000000000) := cos_encl2 _ (105/64) (isub (-91497189/1250000000) (-331728577/5000000000) (imul_py (-697719391/10000000000) (-27908611/400000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34258121/10000000000) (34258121/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4986587383/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4989012891/5000000000) := sin_encl2 _ (105/64) (iadd (4986587383/5000000000) (4989012891/5000000000) (imul_nn (9975570861/10000000000) (9975629687/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-479219/2000000000) (479219/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-350472141/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-314242393/10000000000) := imul_px (-350472141/10000000000) (-314242393/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2361866393/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (191099863/400000000) := imul_nn (2361866393/5000000000) (191099863/400000000) hp4 hs4 (by norm_num)
  have hS4 : (15798613447/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7959090547/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (301500113/200000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1522593821/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (996607/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1000705/524288) := imul_nn (996607/524288) (1000705/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3901/2048) (2049/524288) (by norm_num) hx5
  have hc5 : (-828765609/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-324119337/1000000000) := cos_encl2 _ (3901/2048) (isub (-828765609/2500000000) (-324119337/1000000000) (imul_py (-3278140421/10000000000) (-655623077/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-7384403/2000000000) (7384403/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4717269523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4730117087/5000000000) := sin_encl2 _ (3901/2048) (iadd (4717269523/5000000000) (4730117087/5000000000) (imul_nn (1889470107/2000000000) (1889484537/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12811489/10000000000) (12811489/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-704910587/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-170147783/1250000000) := imul_px (-704910587/5000000000) (-170147783/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (3962160153/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2011611953/5000000000) := imul_nn (3962160153/10000000000) (2011611953/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (14388792273/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1455699883/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19037165803/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4812290529/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2219097/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2228135/1048576) := imul_nn (2219097/1048576) (2228135/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4343/2048) (4519/1048576) (by norm_num) hx6
  have hc6 : (-5261990241/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5188451399/10000000000) := cos_encl2 _ (4343/2048) (isub (-5261990241/10000000000) (-5188451399/10000000000) (imul_py (-5225245083/10000000000) (-5225196557/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18372579/5000000000) (18372579/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (340145779/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1068595207/1250000000) := sin_encl2 _ (4343/2048) (iadd (340145779/400000000) (1068595207/1250000000) (imul_nn (341046539/400000000) (266445083/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-22519/10000000) (22519/10000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1015610947/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1974992291/10000000000) := imul_px (-1015610947/5000000000) (-1974992291/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3236925817/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1649987081/5000000000) := imul_nn (3236925817/10000000000) (1649987081/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (12357570379/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12582006539/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1113704581/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11274568139/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2410263/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2419945/1048576) := imul_nn (2410263/1048576) (2419945/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4717/2048) (4841/1048576) (by norm_num) hx7
  have hc7 : (-840135629/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6652357883/10000000000) := cos_encl2 _ (4717/2048) (isub (-840135629/1250000000) (-6652357883/10000000000) (imul_py (-6686757089/10000000000) (-3343342913/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-34327943/10000000000) (34327943/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3702295703/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7466412653/10000000000) := sin_encl2 _ (4717/2048) (iadd (3702295703/5000000000) (7466412653/10000000000) (imul_nn (929432801/1250000000) (7435541651/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15435501/5000000000) (15435501/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2390458503/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-582578877/2500000000) := imul_px (-2390458503/10000000000) (-582578877/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1296911147/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (165971617/625000000) := imul_nn (1296911147/5000000000) (165971617/625000000) hp7 hs7 (by norm_num)
  have hS7 : (2491777969/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10251691031/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12433956957/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (504093643/200000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2586325/1048576) := imul_nn (2575659/1048576) (2586325/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5041/2048) (5333/1048576) (by norm_num) hx8
  have hc8 : (-3903332233/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-309703623/400000000) := cos_encl2 _ (5041/2048) (isub (-3903332233/5000000000) (-309703623/400000000) (imul_py (-3887338899/5000000000) (-7774577243/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-7996667/2500000000) (7996667/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6249604779/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1582192323/2500000000) := sin_encl2 _ (5041/2048) (iadd (6249604779/10000000000) (1582192323/2500000000) (imul_nn (1572286591/2500000000) (6289227707/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7908317/2000000000) (7908317/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-517284137/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-630963397/2500000000) := imul_px (-517284137/2000000000) (-630963397/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (8148739/40000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1048390121/5000000000) := imul_nn (8148739/40000000) (1048390121/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (7380691191/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7727837443/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3363137333/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3412682799/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2721475/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2732349/1048576) := imul_nn (2721475/1048576) (2732349/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2663/1024) (5437/1048576) (by norm_num) hx9
  have hc9 : (-8598609943/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8545087983/10000000000) := cos_encl2 _ (2663/1024) (isub (-8598609943/10000000000) (-8545087983/10000000000) (imul_py (-8571906579/10000000000) (-8571791347/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6675841/2500000000) (6675841/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5105476343/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5194438429/10000000000) := sin_encl2 _ (2663/1024) (iadd (5105476343/10000000000) (5194438429/10000000000) (imul_nn (514992277/1000000000) (2574996001/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44446427/10000000000) (44446427/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2676006001/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-326760859/1250000000) := imul_px (-2676006001/10000000000) (-326760859/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (1561851523/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (808290439/5000000000) := imul_nn (1561851523/10000000000) (808290439/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (470468519/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5113750571/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28466950187/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2891804327/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1425787/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1431685/524288) := imul_nn (1425787/524288) (1431685/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5581/2048) (2949/524288) (by norm_num) hx10
  have hc10 : (-458394037/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2280556299/2500000000) := cos_encl2 _ (5581/2048) (isub (-458394037/500000000) (-2280556299/2500000000) (imul_py (-4572562651/5000000000) (-4572490317/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11377719/5000000000) (11377719/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1997036261/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (819402999/2000000000) := sin_encl2 _ (5581/2048) (iadd (1997036261/5000000000) (819402999/2000000000) (imul_nn (4045511759/10000000000) (2022787879/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-51439237/10000000000) (51439237/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2697858303/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1318281317/5000000000) := imul_px (-2697858303/10000000000) (-1318281317/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (288597961/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1205640239/10000000000) := imul_nn (288597961/2500000000) (1205640239/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2006826887/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2477187937/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (29621342031/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30123683509/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2969595/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2981893/1048576) := imul_nn (2969595/1048576) (2981893/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1453/512) (6149/1048576) (by norm_num) hx11
  have hc11 : (-1194987027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-952465813/1000000000) := cos_encl2 _ (1453/512) (isub (-1194987027/1250000000) (-952465813/1000000000) (imul_py (-954235921/1000000000) (-149096799/156250000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8768503/5000000000) (8768503/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1467269691/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3046506329/10000000000) := sin_encl2 _ (1453/512) (iadd (1467269691/5000000000) (3046506329/10000000000) (imul_nn (598099429/2000000000) (1495274283/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55957763/10000000000) (55957763/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-668580259/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1307505207/5000000000) := imul_px (-668580259/2500000000) (-1307505207/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (80568257/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (106530131/1250000000) := imul_nn (80568257/1000000000) (106530131/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (-667494149/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-137822477/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30427024601/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (30975924557/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3077457/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3090095/1048576) := imul_nn (3077457/1048576) (3090095/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6023/2048) (6319/1048576) (by norm_num) hx12
  have hc12 : (-9811335349/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2446783257/2500000000) := cos_encl2 _ (6023/2048) (isub (-9811335349/10000000000) (-2446783257/2500000000) (imul_py (-9799323157/10000000000) (-489957261/500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-375381/312500000) (375381/312500000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (241776959/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (513089641/2500000000) := sin_encl2 _ (6023/2048) (iadd (241776959/1250000000) (513089641/2500000000) (imul_nn (99663451/500000000) (15572697/78125000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-14763337/2500000000) (14763337/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-327584483/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2563947329/10000000000) := imul_px (-327584483/1250000000) (-2563947329/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (126677217/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (548199237/10000000000) := imul_nn (126677217/2500000000) (548199237/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-3288170013/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1350884903/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (30933733469/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (15762061897/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (24817/8192) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (24919/8192) := imul_nn (24817/8192) (24919/8192) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6217/2048) (51/8192) (by norm_num) hx13
  have hc13 : (-9950511017/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1987430239/2000000000) := cos_encl2 _ (6217/2048) (isub (-9950511017/10000000000) (-1987430239/2000000000) (imul_py (-4971963729/5000000000) (-4971867377/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-6583559/10000000000) (6583559/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (124446619/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1119406997/10000000000) := sin_encl2 _ (6217/2048) (iadd (124446619/1250000000) (1119406997/10000000000) (imul_nn (1057479727/10000000000) (528750111/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2476271/400000000) (2476271/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-50944027/200000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1246655747/5000000000) := imul_px (-50944027/200000000) (-1246655747/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (124898647/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (286553627/10000000000) := imul_nn (124898647/5000000000) (286553627/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5835371363/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-51950813/100000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (31183530763/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (31810677421/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3268739/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3281789/1048576) := imul_nn (3268739/1048576) (3281789/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6397/2048) (6525/1048576) (by norm_num) hx14
  have hc14 : (-9999493287/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-999705249/1000000000) := cos_encl2 _ (6397/2048) (isub (-9999493287/10000000000) (-999705249/1000000000) (imul_py (-9998369679/10000000000) (-4999088049/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-140451/1250000000) (140451/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (118344559/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (121391133/5000000000) := sin_encl2 _ (6397/2048) (iadd (118344559/10000000000) (121391133/5000000000) (imul_nn (705319/39062500) (180565161/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-12443421/2000000000) (12443421/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2460921277/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1205055661/5000000000) := imul_px (-2460921277/10000000000) (-1205055661/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (5706153/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (7468729/1250000000) := imul_nn (5706153/2000000000) (7468729/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-51851829/62500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3802596311/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (3901507691/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (31870427253/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (104811/32768) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (105237/32768) := imul_nn (104811/32768) (105237/32768) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1641/512) (213/32768) (by norm_num) hx15
  have hc15 : (-9983978683/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9975519961/10000000000) := cos_encl2 _ (1641/512) (isub (-9983978683/10000000000) (-9975519961/10000000000) (imul_py (-9979854743/10000000000) (-9979643901/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-206197/500000000) (206197/500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-136582/1953125) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-569543449/10000000000) := sin_encl2 _ (1641/512) (iadd (-136582/1953125) (-569543449/10000000000) (imul_py (-634428347/10000000000) (-317207471/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64871493/10000000000) (64871493/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-592168711/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-579280119/2500000000) := imul_px (-592168711/2500000000) (-579280119/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-25923/1562500) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-66146967/5000000000) := imul_px (-25923/1562500) (-66146967/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2666241871/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4961156549/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (3880769291/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (31738133319/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (858553/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (862023/262144) := imul_nn (858553/262144) (862023/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6721/2048) (1735/262144) (by norm_num) hx16
  have hc16 : (-9911201849/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4946247281/5000000000) := cos_encl2 _ (6721/2048) (isub (-9911201849/10000000000) (-4946247281/5000000000) (imul_py (-2475489161/2500000000) (-9901739767/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1849041/2000000000) (1849041/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1462409259/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1331306467/10000000000) := sin_encl2 _ (6721/2048) (iadd (-1462409259/10000000000) (-1331306467/10000000000) (imul_py (-1396873161/10000000000) (-279368513/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-32768049/5000000000) (32768049/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1136077193/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2219267113/10000000000) := imul_px (-1136077193/5000000000) (-2219267113/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-335259/10000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-149331629/5000000000) := imul_px (-335259/10000000) (-149331629/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1293712187/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12141580211/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (959715479/312500000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (31439470061/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (438663/131072) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (440441/131072) := imul_nn (438663/131072) (440441/131072) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1717/512) (889/131072) (by norm_num) hx17
  have hc17 : (-9790548837/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-488089559/500000000) := cos_encl2 _ (1717/512) (isub (-9790548837/10000000000) (-488089559/500000000) (imul_py (-9776282443/10000000000) (-4888028787/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-7133197/5000000000) (7133197/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1084855167/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2037046059/10000000000) := sin_encl2 _ (1717/512) (iadd (-1084855167/5000000000) (-2037046059/10000000000) (imul_py (-525850597/2500000000) (-420670801/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33153973/5000000000) (33153973/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1086679157/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-42390671/200000000) := imul_px (-1086679157/5000000000) (-42390671/200000000) hp17 hc17 (by norm_num)
  have hi17 : (-481643887/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-442294593/10000000000) := imul_px (-481643887/10000000000) (-442294593/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-1888810023/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-14261113761/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (30229251441/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (7749293867/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (1789917/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1797155/524288) := imul_nn (1789917/524288) (1797155/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3503/1024) (3619/524288) (by norm_num) hx18
  have hc18 : (-4815750251/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9593211639/10000000000) := cos_encl2 _ (3503/1024) (isub (-4815750251/5000000000) (-9593211639/10000000000) (imul_py (-9612470573/10000000000) (-300382549/312500000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-19029929/10000000000) (19029929/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2823235969/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2690466389/10000000000) := sin_encl2 _ (3503/1024) (iadd (-2823235969/10000000000) (-2690466389/10000000000) (imul_py (-2756884019/10000000000) (-2756818339/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-1327039/200000000) (1327039/200000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2074104903/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1009865079/5000000000) := imul_px (-2074104903/10000000000) (-1009865079/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-607972513/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-35402743/625000000) := imul_px (-607972513/10000000000) (-35402743/625000000) hp18 hs18 (by norm_num)
  have hS18 : (-17184585087/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16280843919/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1851329933/625000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1521536579/500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3646743/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3661545/1048576) := imul_nn (3646743/1048576) (3661545/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7137/2048) (7401/1048576) (by norm_num) hx19
  have hc19 : (-4720172317/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-293518721/312500000) := cos_encl2 _ (7137/2048) (isub (-4720172317/5000000000) (-293518721/312500000) (imul_py (-9416589131/10000000000) (-376654183/400000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-23755503/10000000000) (23755503/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-429018833/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-65982791/200000000) := sin_encl2 _ (7137/2048) (iadd (-429018833/1250000000) (-65982791/200000000) (imul_py (-134627481/400000000) (-3365603189/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-66463639/10000000000) (66463639/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1975378359/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2400863/12500000) := imul_px (-1975378359/10000000000) (-2400863/12500000) hp19 hc19 (by norm_num)
  have hi19 : (-359086263/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-674640279/10000000000) := imul_px (-359086263/5000000000) (-674640279/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-9579981723/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18201534319/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (14451553201/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (29756091301/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3710605/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3725683/1048576) := imul_nn (3710605/1048576) (3725683/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3631/1024) (7539/1048576) (by norm_num) hx20
  have hc20 : (-1844408037/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9165236387/10000000000) := cos_encl2 _ (3631/1024) (isub (-1844408037/2000000000) (-9165236387/10000000000) (imul_py (-9193757099/10000000000) (-9193519473/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-14141543/5000000000) (14141543/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3999906921/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3867603601/10000000000) := sin_encl2 _ (3631/1024) (iadd (-3999906921/10000000000) (-3867603601/10000000000) (imul_py (-3933806099/10000000000) (-3933704423/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-33050411/5000000000) (33050411/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-469456239/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1823085011/10000000000) := imul_px (-469456239/2500000000) (-1823085011/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-814475419/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-769316781/10000000000) := imul_px (-814475419/10000000000) (-769316781/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-10518894201/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2002461933/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (28088630983/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (724669363/250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (1885519/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1893041/524288) := imul_nn (1885519/524288) (1893041/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1845/512) (3761/524288) (by norm_num) hx21
  have hc21 : (-4491970877/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-35679083/40000000) := cos_encl2 _ (1845/512) (isub (-4491970877/5000000000) (-35679083/40000000) (imul_py (-8951971419/10000000000) (-1790348217/2000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-6394067/2000000000) (6394067/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-904184199/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4392371703/10000000000) := sin_encl2 _ (1845/512) (iadd (-904184199/2000000000) (-4392371703/10000000000) (imul_py (-891340737/2000000000) (-4456589013/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-6421731/1000000000) (6421731/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-356507157/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1728202073/10000000000) := imul_px (-356507157/2000000000) (-1728202073/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-224252997/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-851020289/10000000000) := imul_px (-224252997/2500000000) (-851020289/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-22820324187/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-21752821403/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (5438323799/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (28135754231/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3828659/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3844173/1048576) := imul_nn (3828659/1048576) (3844173/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7493/2048) (7757/1048576) (by norm_num) hx22
  have hc22 : (-8729142029/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-865576207/1000000000) := cos_encl2 _ (7493/2048) (isub (-8729142029/10000000000) (-865576207/1000000000) (imul_py (-271642843/312500000) (-8692333123/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-36571053/10000000000) (36571053/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1001581507/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2439581519/5000000000) := sin_encl2 _ (7493/2048) (iadd (-1001581507/2000000000) (-2439581519/5000000000) (imul_py (-2471801461/5000000000) (-4943467651/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-64304613/10000000000) (64304613/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1689700699/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-408879403/2500000000) := imul_px (-1689700699/10000000000) (-408879403/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-19387621/200000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-115240533/1250000000) := imul_px (-19387621/200000000) (-115240533/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-12255012443/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-4677667803/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (5244447589/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (27213829967/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3883269/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3899131/1048576) := imul_nn (3883269/1048576) (3899131/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (475/128) (7931/1048576) (by norm_num) hx23
  have hc23 : (-4231658599/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-838152861/1000000000) := cos_encl2 _ (475/128) (isub (-4231658599/5000000000) (-838152861/1000000000) (imul_py (-2105635841/2500000000) (-2105575611/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-20386917/5000000000) (20386917/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-272725413/500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-665868089/1250000000) := sin_encl2 _ (475/128) (iadd (-272725413/500000000) (-665868089/1250000000) (imul_py (-2695401793/5000000000) (-2695324693/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-31852337/5000000000) (31852337/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1600011463/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-386550753/2500000000) := imul_px (-1600011463/10000000000) (-386550753/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-16112321/156250000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-61418823/625000000) := imul_px (-16112321/156250000) (-61418823/625000000) hp23 hs23 (by norm_num)
  have hS23 : (-26110036349/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-24934542027/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (25191049401/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (26231128799/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (1968217/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1976231/524288) := imul_nn (1968217/524288) (1976231/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (963/256) (4007/524288) (by norm_num) hx24
  have hc24 : (-8182466723/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8093399273/10000000000) := cos_encl2 _ (963/256) (isub (-8182466723/10000000000) (-8093399273/10000000000) (imul_py (-4069025919/5000000000) (-4068907079/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-8882977/2000000000) (8882977/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2936787447/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5749011041/10000000000) := sin_encl2 _ (963/256) (iadd (-2936787447/5000000000) (-5749011041/10000000000) (imul_py (-5811377831/10000000000) (-726401013/1250000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-62197063/10000000000) (62197063/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1512332729/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-291837071/2000000000) := imul_px (-1512332729/10000000000) (-291837071/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (-21711789/200000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1036507953/10000000000) := imul_px (-21711789/200000000) (-1036507953/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-13811184539/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-13196863691/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (24105459951/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (12597310423/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (3986997/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4003275/1048576) := imul_nn (3986997/1048576) (4003275/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7803/2048) (8139/1048576) (by norm_num) hx25
  have hc25 : (-1579168199/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7799390057/10000000000) := cos_encl2 _ (7803/2048) (isub (-1579168199/2000000000) (-7799390057/10000000000) (imul_py (-7847733729/10000000000) (-7847497323/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-24053633/5000000000) (24053633/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-3129371017/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6136727811/10000000000) := sin_encl2 _ (7803/2048) (iadd (-3129371017/5000000000) (-6136727811/10000000000) (imul_py (-247913131/400000000) (-619764157/1000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-60913759/10000000000) (60913759/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-714024599/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1375571643/10000000000) := imul_px (-714024599/5000000000) (-1375571643/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1131961947/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-270582337/2500000000) := imul_px (-1131961947/10000000000) (-270582337/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (-7262604569/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-1110771961/400000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (5743374501/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (12056145749/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2971773/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (4035577/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4051975/1048576) := imul_nn (4035577/1048576) (4051975/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3949/1024) (8199/1048576) (by norm_num) hx26
  have hc26 : (-3801576751/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1500082457/2000000000) := cos_encl2 _ (3949/1024) (isub (-3801576751/5000000000) (-1500082457/2000000000) (imul_py (-1887974581/2500000000) (-7551667463/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-25627589/5000000000) (25627589/5000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1322822231/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-259832461/400000000) := sin_encl2 _ (3949/1024) (iadd (-1322822231/2000000000) (-259832461/400000000) (imul_py (-3277530767/5000000000) (-3277430573/5000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-59049621/10000000000) (59049621/10000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1346757787/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-2072267/16000000) := imul_px (-1346757787/10000000000) (-2072267/16000000) hp26 hc26 (by norm_num)
  have hi26 : (-1171567259/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-560846497/5000000000) := imul_px (-1171567259/10000000000) (-560846497/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (-30397176063/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-290644659/100000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (4360386149/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2873824813/1250000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (182049/1048576) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (1020553/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1024631/262144) := imul_nn (1020553/262144) (1024631/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7989/2048) (2039/262144) (by norm_num) hx27
  have hc27 : (-913352579/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1439902159/2000000000) := cos_encl2 _ (7989/2048) (isub (-913352579/1250000000) (-1439902159/2000000000) (imul_py (-362663771/500000000) (-7253056007/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-13386303/2500000000) (13386303/2500000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-867557049/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6827413763/10000000000) := sin_encl2 _ (7989/2048) (iadd (-867557049/1250000000) (-6827413763/10000000000) (imul_py (-6884039199/10000000000) (-1720957739/2500000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-56417193/10000000000) (56417193/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-634288497/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-152271319/1250000000) := imul_px (-634288497/5000000000) (-152271319/1250000000) hp27 hc27 (by norm_num)
  have hi27 : (-1204970499/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-231042209/2000000000) := imul_px (-1204970499/10000000000) (-231042209/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (-31665753057/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-7570659113/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (10298480123/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (21835387459/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (357131/2097152) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (4127099/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4143749/1048576) := imul_nn (4127099/1048576) (4143749/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8077/2048) (8325/1048576) (by norm_num) hx28
  have hc28 : (-7007950913/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-861697001/1250000000) := cos_encl2 _ (8077/2048) (isub (-7007950913/10000000000) (-861697001/1250000000) (imul_py (-1390174599/2000000000) (-3475326963/5000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-28538959/5000000000) (28538959/5000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-7244438747/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1426768299/2000000000) := sin_encl2 _ (8077/2048) (iadd (-7244438747/10000000000) (-1426768299/2000000000) (imul_py (-1797313353/2500000000) (-718902683/1000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-11037067/2000000000) (11037067/2000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-596703653/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-571880859/5000000000) := imul_px (-596703653/5000000000) (-571880859/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (-1233679607/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-9247077/78125000) := imul_px (-1233679607/10000000000) (-9247077/78125000) hp28 hs28 (by norm_num)
  have hS28 : (-32859160363/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-3142639817/1000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (19363280639/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (20651761603/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (350535/2097152) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (2085251/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (2093693/524288) := imul_nn (2085251/524288) (2093693/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4081/1024) (4221/524288) (by norm_num) hx29
  have hc29 : (-3353371447/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3293111563/5000000000) := cos_encl2 _ (4081/1024) (isub (-3353371447/5000000000) (-3293111563/5000000000) (imul_py (-3323295357/5000000000) (-3323187653/5000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-3007609/500000000) (3007609/500000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1504995803/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7417714551/10000000000) := sin_encl2 _ (4081/1024) (iadd (-1504995803/2000000000) (-7417714551/10000000000) (imul_py (-3735733927/5000000000) (-466951607/625000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-53511161/10000000000) (53511161/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1121019421/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1072289821/10000000000) := imul_px (-1121019421/10000000000) (-1072289821/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-251557209/2000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-603831639/5000000000) := imul_px (-251557209/2000000000) (-603831639/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-4247522473/1250000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-32498687991/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (9052747297/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (777763933/400000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (167625/1048576) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1377113/8388608) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (2106413/524288) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (2115027/524288) := imul_nn (2106413/524288) (2115027/524288) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8245/2048) (4307/524288) (by norm_num) hx30
  have hc30 : (-1280391357/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-784332967/1250000000) := cos_encl2 _ (8245/2048) (isub (-1280391357/2000000000) (-784332967/1250000000) (imul_py (-6338417199/10000000000) (-3169101661/5000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-31769793/5000000000) (31769793/5000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3893348799/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7682297041/10000000000) := sin_encl2 _ (8245/2048) (iadd (-3893348799/5000000000) (-7682297041/10000000000) (imul_py (-3867313907/5000000000) (-309374673/400000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-6508723/1250000000) (6508723/1250000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-42039003/400000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-501532797/5000000000) := imul_px (-42039003/400000000) (-501532797/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1278300583/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-307022343/2500000000) := imul_px (-1278300583/10000000000) (-307022343/2500000000) hp30 hs30 (by norm_num)
  have hS30 : (-35031154859/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-6700350717/2000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (16827194011/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (18216008953/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1317505/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (338333/2097152) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (16615/4096) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (16681/4096) := imul_nn (16615/4096) (16681/4096) hT hL31 (by norm_num)
  have hd31 := dtrig _ (2081/512) (33/4096) (by norm_num) hx31
  have hc31 : (-6099656973/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-298549243/500000000) := cos_encl2 _ (2081/512) (isub (-6099656973/10000000000) (-298549243/500000000) (imul_py (-754427357/1250000000) (-6035222977/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-64238117/10000000000) (64238117/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-8021938141/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3962214483/5000000000) := sin_encl2 _ (2081/512) (iadd (-8021938141/10000000000) (-3962214483/5000000000) (imul_py (-398665647/500000000) (-7973054167/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-48625201/10000000000) (48625201/10000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-61503507/625000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-468897963/5000000000) := imul_px (-61503507/625000000) (-468897963/5000000000) hp31 hc31 (by norm_num)
  have hi31 : (-258835449/2000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1244601581/10000000000) := imul_px (-258835449/2000000000) (-1244601581/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-36015210971/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-34439549511/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (7766508383/5000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (4242851843/2500000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2590297/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2661395/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (4292765/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4309859/1048576) := imul_nn (4292765/1048576) (4309859/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8401/2048) (8547/1048576) (by norm_num) hx32
  have hc32 : (-1449560119/2500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-5664461757/10000000000) := cos_encl2 _ (8401/2048) (isub (-1449560119/2500000000) (-5664461757/10000000000) (imul_py (-1432861579/2500000000) (-5731255917/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-834927/125000000) (834927/125000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-1030157451/1250000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8147552723/10000000000) := sin_encl2 _ (8401/2048) (iadd (-1030157451/1250000000) (-8147552723/10000000000) (imul_py (-8194542277/10000000000) (-4097135027/5000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-46717331/10000000000) (46717331/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-183956721/2000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-874557393/10000000000) := imul_px (-183956721/2000000000) (-874557393/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-326830851/2500000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-314482769/2500000000) := imul_px (-326830851/2500000000) (-314482769/2500000000) hp32 hs32 (by norm_num)
  have hS32 : (-2308437161/625000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-4414263363/1250000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (7112846681/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (1964184537/1250000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (636921/4194304) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1309121/8388608) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (33835/8192) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (33973/8192) := imul_nn (33835/8192) (33973/8192) hT hL33 (by norm_num)
  have hd33 := dtrig _ (2119/512) (69/8192) (by norm_num) hx33
  have hc33 : (-5498320111/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5356642323/10000000000) := cos_encl2 _ (2119/512) (isub (-5498320111/10000000000) (-5356642323/10000000000) (imul_py (-2713788741/5000000000) (-678423119/1250000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-70742629/10000000000) (70742629/10000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-527788039/625000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1670575867/2000000000) := sin_encl2 _ (2119/512) (iadd (-527788039/625000000) (-1670575867/2000000000) (imul_py (-524930809/625000000) (-1679719003/2000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-285723/62500000) (285723/62500000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-214516113/2500000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-813426491/10000000000) := imul_px (-214516113/2500000000) (-813426491/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1317860423/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-634208233/5000000000) := imul_px (-1317860423/10000000000) (-634208233/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-9448264757/2500000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-7225506679/2000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (12907832939/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (1444505983/1000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2507013/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (1288523/8388608) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (4367857/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4385295/1048576) := imul_nn (4367857/1048576) (4385295/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (2137/512) (8719/1048576) (by norm_num) hx34
  have hc34 : (-2600195799/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-5057452947/10000000000) := cos_encl2 _ (2137/512) (isub (-2600195799/5000000000) (-5057452947/10000000000) (imul_py (-5129010929/10000000000) (-320552101/625000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-71380669/10000000000) (71380669/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8627125259/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8541532151/10000000000) := sin_encl2 _ (2137/512) (iadd (-8627125259/10000000000) (-8541532151/10000000000) (imul_py (-858447709/1000000000) (-53651127/62500000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-42648169/10000000000) (42648169/10000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-798800491/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-188933317/2500000000) := imul_px (-798800491/10000000000) (-188933317/2500000000) hp34 hc34 (by norm_num)
  have hi34 : (-165645023/1250000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1276357897/10000000000) := imul_px (-165645023/1250000000) (-1276357897/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-38591859519/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-36883266663/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (2316534551/2000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (13168701933/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2468143/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (39651/262144) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (2201797/524288) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (2210619/524288) := imul_nn (2201797/524288) (2210619/524288) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4309/1024) (4411/524288) (by norm_num) hx35
  have hc35 : (-613289247/1250000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4758830219/10000000000) := cos_encl2 _ (4309/1024) (isub (-613289247/1250000000) (-4758830219/10000000000) (imul_py (-4832657617/10000000000) (-2416243289/5000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-73656359/10000000000) (73656359/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1759079139/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4356884253/5000000000) := sin_encl2 _ (4309/1024) (iadd (-1759079139/2000000000) (-4356884253/5000000000) (imul_py (-350189481/400000000) (-1094303397/1250000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-4065867/1000000000) (4065867/1000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-742112181/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-28003391/400000000) := imul_px (-742112181/10000000000) (-28003391/400000000) hp35 hc35 (by norm_num)
  have hi35 : (-332590327/2500000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-80119173/625000000) := imul_px (-332590327/2500000000) (-80119173/625000000) hp35 hs35 (by norm_num)
  have hS35 : (-393339717/100000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-18791675719/5000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (10252311447/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (2377359033/2000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2430945/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2499969/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (2219097/524288) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (2228135/524288) := imul_nn (2219097/524288) (2228135/524288) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4343/1024) (4519/524288) (by norm_num) hx36
  have hc36 : (-4616163749/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4462393161/10000000000) := cos_encl2 _ (4343/1024) (isub (-4616163749/10000000000) (-4462393161/10000000000) (imul_py (-2269681383/5000000000) (-141849817/312500000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-76800983/10000000000) (76800983/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8949467671/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2217721087/2500000000) := sin_encl2 _ (4343/1024) (iadd (-8949467671/10000000000) (-2217721087/2500000000) (imul_py (-8910341503/10000000000) (-2227502629/2500000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-4890771/1250000000) (4890771/1250000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-21495421/312500000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-646581193/10000000000) := imul_px (-21495421/312500000) (-646581193/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-333389517/2500000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1285352227/10000000000) := imul_px (-333389517/2500000000) (-1285352227/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-10005456293/2500000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-38229932631/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (8918753379/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (5300721469/5000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (299413/2097152) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (615961/4194304) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (279537/65536) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (280655/65536) := imul_nn (279537/65536) (280655/65536) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8753/2048) (559/65536) (by norm_num) hx37
  have hc37 : (-4322713407/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4168102941/10000000000) := cos_encl2 _ (8753/2048) (isub (-4322713407/10000000000) (-4168102941/10000000000) (imul_py (-849097079/2000000000) (-4245330953/10000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-19307003/2500000000) (19307003/2500000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-2272566087/2500000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-450875493/500000000) := sin_encl2 _ (8753/2048) (iadd (-2272566087/2500000000) (-450875493/500000000) (imul_py (-9054051787/10000000000) (-9053722421/10000000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-36212561/10000000000) (36212561/10000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-634818763/10000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-297542621/5000000000) := imul_px (-634818763/10000000000) (-297542621/5000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1334964829/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-12874411/100000000) := imul_px (-1334964829/10000000000) (-12874411/100000000) hp37 hs37 (by norm_num)
  have hS37 : (-8131328787/2000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-38825017873/10000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (151675771/200000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (4657000919/5000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (590279/4194304) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2429183/16777216) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (563203/131072) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (565501/131072) := imul_nn (563203/131072) (565501/131072) hT hL38 (by norm_num)
  have hd38 := dtrig _ (4409/1024) (1149/131072) (by norm_num) hx38
  have hc38 : (-1009136479/2500000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-242210817/625000000) := cos_encl2 _ (4409/1024) (isub (-1009136479/2500000000) (-242210817/625000000) (imul_py (-494504437/1250000000) (-988970873/2500000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-4025521/500000000) (4025521/500000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-9218893099/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-9149181619/10000000000) := sin_encl2 _ (4409/1024) (iadd (-9218893099/10000000000) (-9149181619/10000000000) (imul_py (-4592106901/5000000000) (-2295965229/2500000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-34679297/10000000000) (34679297/10000000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-73056733/1250000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-27269737/500000000) := imul_px (-73056733/1250000000) (-27269737/500000000) hp38 hc38 (by norm_num)
  have hi38 : (-133480897/1000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-321899043/2500000000) := imul_px (-133480897/1000000000) (-321899043/2500000000) hp38 hs38 (by norm_num)
  have hS38 : (-41241097799/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-39370412613/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (312448979/500000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (4013202833/5000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2328285/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (598973/4194304) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (2268657/524288) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (2277903/524288) := imul_nn (2268657/524288) (2277903/524288) hT hL39 (by norm_num)
  have hd39 := dtrig _ (555/128) (4623/524288) (by norm_num) hx39
  have hc39 : (-3758229717/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-1797041247/5000000000) := cos_encl2 _ (555/128) (isub (-3758229717/10000000000) (-1797041247/5000000000) (imul_py (-919056891/2500000000) (-3676084647/10000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-82002153/10000000000) (82002153/10000000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-4666082909/5000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4633486369/5000000000) := sin_encl2 _ (555/128) (iadd (-4666082909/5000000000) (-4633486369/5000000000) (imul_py (-4649875023/5000000000) (-929938851/1000000000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-8103943/2500000000) (8103943/2500000000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-536698849/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-498774549/10000000000) := imul_px (-536698849/10000000000) (-498774549/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-1332691993/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-321509743/2500000000) := imul_px (-1332691993/10000000000) (-321509743/2500000000) hp39 hs39 (by norm_num)
  have hS39 : (-5222224581/1250000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-19934593581/5000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (4916287587/10000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (3370183347/5000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (2296725/16777216) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2363883/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (2284579/524288) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (2293725/524288) := imul_nn (2284579/524288) (2293725/524288) hT hL40 (by norm_num)
  have hd40 := dtrig _ (4471/1024) (4573/524288) (by norm_num) hx40
  have hc40 : (-3475099363/10000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1655436479/5000000000) := cos_encl2 _ (4471/1024) (isub (-3475099363/10000000000) (-1655436479/5000000000) (imul_py (-424131337/1250000000) (-27143373/80000000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-82048667/10000000000) (82048667/10000000000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9436359121/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-9376810843/10000000000) := sin_encl2 _ (4471/1024) (iadd (-9436359121/10000000000) (-9376810843/10000000000) (imul_py (-1175845487/1250000000) (-2351601517/2500000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-1183809/400000000) (1183809/400000000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-489635963/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-90648707/2000000000) := imul_px (-489635963/10000000000) (-90648707/2000000000) hp40 hc40 (by norm_num)
  have hi40 : (-332391991/2500000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1283643/10000000) := imul_px (-332391991/2500000000) (-1283643/10000000) hp40 hs40 (by norm_num)
  have hS40 : (-42267432611/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-40322430697/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (3586719623/10000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (2728361847/5000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (566589/4194304) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (583269/4194304) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (4599743/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4618305/1048576) := imul_nn (4599743/1048576) (4618305/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (4501/1024) (9281/1048576) (by norm_num) hx41
  have hc41 : (-1600074519/5000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-606363899/2000000000) := cos_encl2 _ (4501/1024) (isub (-1600074519/5000000000) (-606363899/2000000000) (imul_py (-194752831/625000000) (-3115923237/10000000000) pt117.1 hd41.1 (by norm_num)) (imul_nx (-42051871/5000000000) (42051871/5000000000) pt117.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9529699079/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-118427079/125000000) := sin_encl2 _ (4501/1024) (iadd (-9529699079/10000000000) (-118427079/125000000) (imul_py (-4751059401/5000000000) (-9501746597/10000000000) pt117.2 hd41.1 (by norm_num)) (imul_nx (-27580277/10000000000) (27580277/10000000000) pt117.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-222509829/5000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-20477719/500000000) := imul_px (-222509829/5000000000) (-20477719/500000000) hp41 hc41 (by norm_num)
  have hi41 : (-662610299/5000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-1279821019/10000000000) := imul_px (-662610299/5000000000) (-1279821019/10000000000) hp41 hs41 (by norm_num)
  have hS41 : (-42712452269/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-40731985077/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (90459961/400000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (167076107/400000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (1118553/8388608) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2303399/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (4629477/1048576) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (4647963/1048576) := imul_nn (4629477/1048576) (4647963/1048576) hT hL42 (by norm_num)
  have hd42 := dtrig _ (2265/512) (9243/1048576) (by norm_num) hx42
  have hc42 : (-1465116181/5000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-2761114639/10000000000) := cos_encl2 _ (2265/512) (isub (-1465116181/5000000000) (-2761114639/10000000000) (imul_py (-142286439/500000000) (-2845618221/10000000000) pt120.1 hd42.1 (by norm_num)) (imul_nx (-42251791/5000000000) (42251791/5000000000) pt120.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9611628661/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-956108709/1000000000) := sin_encl2 _ (2265/512) (iadd (-9611628661/10000000000) (-956108709/1000000000) (imul_py (-9586544097/10000000000) (-4793085827/5000000000) pt120.2 hd42.1 (by norm_num)) (imul_nx (-6271141/2500000000) (6271141/2500000000) pt120.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-40230121/1000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-73634459/2000000000) := imul_px (-40230121/1000000000) (-73634459/2000000000) hp42 hc42 (by norm_num)
  have hi42 : (-659806009/5000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1274893599/10000000000) := imul_px (-659806009/5000000000) (-1274893599/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-43114753479/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-10275039343/2500000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (941887007/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (725502269/2500000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (2208909/16777216) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (71087/524288) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (582323/131072) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (584653/131072) := imul_nn (582323/131072) (584653/131072) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9117/2048) (1165/131072) (by norm_num) hx43
  have hc43 : (-665931637/2500000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-1245933931/5000000000) := cos_encl2 _ (9117/2048) (isub (-665931637/2500000000) (-1245933931/5000000000) (imul_py (-2577848119/10000000000) (-2577746291/10000000000) pt123.1 hd43.1 (by norm_num)) (imul_nx (-85878429/10000000000) (85878429/10000000000) pt123.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-1936987219/2000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-9638729349/10000000000) := sin_encl2 _ (9117/2048) (iadd (-1936987219/2000000000) (-9638729349/10000000000) (imul_py (-193240471/200000000) (-4830820947/5000000000) pt123.2 hd43.1 (by norm_num)) (imul_nx (-4582509/2000000000) (4582509/2000000000) pt123.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-45146067/1250000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-328082403/10000000000) := imul_px (-45146067/1250000000) (-328082403/10000000000) hp43 hc43 (by norm_num)
  have hi43 : (-262631627/2000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-634523511/5000000000) := imul_px (-262631627/2000000000) (-634523511/5000000000) hp43 hs43 (by norm_num)
  have hS43 : (-8695184403/2000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-1657129591/400000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (-46408891/1250000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (816481027/5000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2181703/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2247171/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (1171803/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1176485/262144) := imul_nn (1171803/262144) (1176485/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (9173/2048) (2341/262144) (by norm_num) hx44
  have hc44 : (-479920489/2000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-2225748217/10000000000) := cos_encl2 _ (9173/2048) (isub (-479920489/2000000000) (-2225748217/10000000000) (imul_py (-2312721441/10000000000) (-2312629221/10000000000) pt126.1 hd44.1 (by norm_num)) (imul_nx (-21720251/2500000000) (21720251/2500000000) pt126.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-2437386013/2500000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-4853924979/5000000000) := sin_encl2 _ (9173/2048) (iadd (-2437386013/2500000000) (-4853924979/5000000000) (imul_py (-2432222743/2500000000) (-4864251519/5000000000) pt126.2 hd44.1 (by norm_num)) (imul_nx (-516327/250000000) (516327/250000000) pt126.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-321407141/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-289435479/10000000000) := imul_px (-321407141/10000000000) (-289435479/10000000000) hp44 hc44 (by norm_num)
  have hi44 : (-261174353/2000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-1262405239/10000000000) := imul_px (-261174353/2000000000) (-1262405239/10000000000) hp44 hs44 (by norm_num)
  have hS44 : (-10949332289/2500000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-20858837627/5000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-1677142893/10000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (74111363/2000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have e1 := imul_nx (19229240937/10000000000) (10264999021/5000000000) hM hS44 (by norm_num)
  have e2 := imul_px (-39779733/200000000) (439457223/10000000000) hT hI44 (by norm_num)
  have e3 := icmul (-3535478551/2500000000) (-3183790269/2500000000) (((44:ℕ)):ℝ) (by positivity) hr44 (by norm_num)
  have hPR : (3098340083/10000000000) ≤ PRe 44 σ t ∧ PRe 44 σ t ≤ (8234294189/10000000000) := iadd (3098340083/10000000000) (8234294189/10000000000) (iadd (17240254287/10000000000) (4193891053/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-25970447523/5000000000) (-49279003893/10000000000) hT hS44 (by norm_num)
  have f2 := imul_nx (-43424627/2500000000) (196540183/2500000000) hM hI44 (by norm_num)
  have f3 := icmul (-2872917883/500000000) (-13886457629/2500000000) (((44:ℕ)):ℝ) (by positivity) hi44 (by norm_num)
  have hPI : (1409387369/5000000000) ≤ PIm 44 σ t ∧ PIm 44 σ t ≤ (334122091/400000000) := isub (1409387369/5000000000) (334122091/400000000) (isub (-26363527889/5000000000) (-9821061077/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3098340083/10000000000)^2 ≤ PRe 44 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1409387369/5000000000)^2 ≤ PIm 44 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 44 σ t (17/32) (69/128) (759/640) (2247171/16777216) (3098340083/10000000000) (1409387369/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp44.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (759/640) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  refine ⟨47, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (759/640) ≤ t ∧ t ≤ (381/320) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (107745/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (108191/131072) := imul_nn (107745/131072) (108191/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1687/2048) (223/131072) (by norm_num) hx2
  have hc2 : (1356479413/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6807372099/10000000000) := cos_encl2 _ (1687/2048) (isub (1356479413/2000000000) (6807372099/10000000000) (imul_nn (424679979/625000000) (13589779/20000000) pt129.1 hd2.1 (by norm_num)) (imul_px (-12482599/10000000000) (12482599/10000000000) pt129.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7325286273/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7348417933/10000000000) := sin_encl2 _ (1687/2048) (iadd (7325286273/10000000000) (7348417933/10000000000) (imul_nn (7336846793/10000000000) (7336857413/10000000000) pt129.2 hd2.1 (by norm_num)) (imul_px (-289013/250000000) (289013/250000000) pt129.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4667766513/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4710395771/10000000000) := imul_nn (4667766513/10000000000) (4710395771/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (252069627/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (508477519/1000000000) := imul_nn (252069627/500000000) (508477519/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (14667766513/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14710395771/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (252069627/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (508477519/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (683087/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (686001/524288) := imul_nn (683087/524288) (686001/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1337/1024) (1457/524288) (by norm_num) hx3
  have hc3 : (2593539987/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2647188157/10000000000) := cos_encl2 _ (1337/1024) (isub (2593539987/10000000000) (2647188157/10000000000) (imul_nn (655089753/2500000000) (655092283/2500000000) pt130.1 hd3.1 (by norm_num)) (imul_px (-1072761/400000000) (1072761/400000000) pt130.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (482162961/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9657860537/10000000000) := sin_encl2 _ (1337/1024) (iadd (482162961/500000000) (9657860537/10000000000) (imul_nn (1930108249/2000000000) (603161157/625000000) pt130.2 hd3.1 (by norm_num)) (imul_px (-291281/400000000) (291281/400000000) pt130.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1434480447/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1476774789/10000000000) := imul_nn (1434480447/10000000000) (1476774789/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1333415609/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5387786627/10000000000) := imul_nn (1333415609/2500000000) (5387786627/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (201278087/125000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (12646227/7812500) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (81055117/78125000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10472561817/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (107745/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (108191/65536) := imul_nn (107745/65536) (108191/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1687/1024) (223/65536) (by norm_num) hx4
  have hc4 : (-199955623/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-731963751/10000000000) := cos_encl2 _ (1687/1024) (isub (-199955623/2500000000) (-731963751/10000000000) (imul_py (-765895339/10000000000) (-95736363/1250000000) pt131.1 hd4.1 (by norm_num)) (imul_px (-33927153/10000000000) (33927153/10000000000) pt131.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1993592647/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9973233199/10000000000) := sin_encl2 _ (1687/1024) (iadd (1993592647/2000000000) (9973233199/10000000000) (imul_nn (1994113871/2000000000) (9970627079/10000000000) pt131.2 hd4.1 (by norm_num)) (imul_nx (-65153/250000000) (65153/250000000) pt131.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-382956439/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-346690121/10000000000) := imul_px (-382956439/10000000000) (-346690121/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4721264377/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4775201877/10000000000) := imul_nn (4721264377/10000000000) (4775201877/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15719290521/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15840480439/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15096319353/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7623881847/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (2001409/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2009599/1048576) := imul_nn (2001409/1048576) (2009599/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3917/2048) (4095/1048576) (by norm_num) hx5
  have hc5 : (-423580183/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1657514107/5000000000) := cos_encl2 _ (3917/2048) (isub (-423580183/1250000000) (-1657514107/5000000000) (imul_py (-167592381/500000000) (-1675911029/5000000000) pt132.1 hd5.1 (by norm_num)) (imul_px (-9198461/2500000000) (9198461/2500000000) pt132.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9408362357/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4717307061/5000000000) := sin_encl2 _ (3917/2048) (iadd (9408362357/10000000000) (4717307061/5000000000) (imul_nn (2355363079/2500000000) (9421524163/10000000000) pt132.2 hd5.1 (by norm_num)) (imul_nx (-13089959/10000000000) (13089959/10000000000) pt132.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-45034771/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1392190189/10000000000) := imul_px (-45034771/312500000) (-1392190189/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (790233381/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4012328277/10000000000) := imul_nn (790233381/2000000000) (4012328277/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14278177849/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (57793161/40000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9523743129/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19260091971/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1113849/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1118471/524288) := imul_nn (1113849/524288) (1118471/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (545/256) (2311/524288) (by norm_num) hx6
  have hc6 : (-5333228929/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-131459927/250000000) := cos_encl2 _ (545/256) (isub (-5333228929/10000000000) (-131459927/250000000) (imul_py (-5295838729/10000000000) (-66197341/125000000) pt133.1 hd6.1 (by norm_num)) (imul_px (-186951/50000000) (186951/50000000) pt133.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1691829991/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4252959617/5000000000) := sin_encl2 _ (545/256) (iadd (1691829991/2000000000) (4252959617/5000000000) (imul_nn (8482493391/10000000000) (4241287899/5000000000) pt133.2 hd6.1 (by norm_num)) (imul_nx (-5835859/2500000000) (5835859/2500000000) pt133.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-411744259/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1000808613/5000000000) := imul_px (-411744259/2000000000) (-1000808613/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3219988907/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (131337449/400000000) := imul_nn (3219988907/10000000000) (131337449/400000000) hp6 hs6 (by norm_num)
  have hS6 : (6109728277/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (97239633/78125000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4453495033/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5635882049/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (604957/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (607459/262144) := imul_nn (604957/262144) (607459/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (37/16) (1251/262144) (by norm_num) hx7
  have hc7 : (-6790636639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1680046817/2500000000) := cos_encl2 _ (37/16) (isub (-6790636639/10000000000) (-1680046817/2500000000) (imul_py (-422215651/625000000) (-6755373491/10000000000) pt134.1 hd7.1 (by norm_num)) (imul_px (-35186223/10000000000) (35186223/10000000000) pt134.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7340864987/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3702712741/5000000000) := sin_encl2 _ (37/16) (iadd (7340864987/10000000000) (3702712741/5000000000) (imul_nn (1474620651/2000000000) (3686593607/5000000000) pt134.2 hd7.1 (by norm_num)) (imul_nx (-8059567/2500000000) (8059567/2500000000) pt134.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1207597807/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1177038043/5000000000) := imul_px (-1207597807/5000000000) (-1177038043/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1285749491/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (526770967/2000000000) := imul_nn (1285749491/5000000000) (526770967/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (490213047/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5046298469/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24838974147/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25177383031/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (323235/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (324573/131072) := imul_nn (323235/131072) (324573/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5061/2048) (669/131072) (by norm_num) hx8
  have hc8 : (-3933717959/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1950977673/2500000000) := cos_encl2 _ (5061/2048) (isub (-3933717959/5000000000) (-1950977673/2500000000) (imul_py (-7835724339/10000000000) (-7835622271/10000000000) pt135.1 hd8.1 (by norm_num)) (imul_px (-31711579/10000000000) (31711579/10000000000) pt135.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3086464729/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (78162481/125000000) := sin_encl2 _ (5061/2048) (iadd (3086464729/5000000000) (78162481/125000000) (imul_nn (388307719/625000000) (3106502217/5000000000) pt135.2 hd8.1 (by norm_num)) (imul_nx (-19997023/5000000000) (19997023/5000000000) pt135.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2606554833/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2543842117/10000000000) := imul_px (-2606554833/10000000000) (-2543842117/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1006095441/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1035838333/5000000000) := imul_nn (1006095441/5000000000) (1035838333/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (7197706107/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7548754821/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26851165029/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27249059697/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2732179/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2743149/1048576) := imul_nn (2732179/1048576) (2743149/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5347/2048) (5485/1048576) (by norm_num) hx9
  have hc9 : (-8650740487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8597666633/10000000000) := cos_encl2 _ (5347/2048) (isub (-8650740487/10000000000) (-8597666633/10000000000) (imul_py (-2156065639/2500000000) (-2156036141/2500000000) pt136.1 hd9.1 (by norm_num)) (imul_px (-26477931/10000000000) (26477931/10000000000) pt136.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (627080667/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5106939963/10000000000) := sin_encl2 _ (5347/2048) (iadd (627080667/1250000000) (5106939963/10000000000) (imul_nn (5061758023/10000000000) (1265456819/2500000000) pt136.2 hd9.1 (by norm_num)) (imul_nx (-45112687/10000000000) (45112687/10000000000) pt136.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1346114873/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-263017157/1000000000) := imul_px (-1346114873/5000000000) (-263017157/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (191834577/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1589350149/10000000000) := imul_nn (191834577/1250000000) (1589350149/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4505476361/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4918583251/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5677168329/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14419204923/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2863369/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2875127/1048576) := imul_nn (2863369/1048576) (2875127/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1401/512) (5879/1048576) (by norm_num) hx10
  have hc10 : (-9212086247/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4583866013/5000000000) := cos_encl2 _ (1401/512) (isub (-9212086247/10000000000) (-4583866013/5000000000) (imul_py (-4594990679/5000000000) (-1837967383/2000000000) pt137.1 hd10.1 (by norm_num)) (imul_px (-22104889/10000000000) (22104889/10000000000) pt137.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (778206353/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (124816993/312500000) := sin_encl2 _ (1401/512) (iadd (778206353/2000000000) (124816993/312500000) (imul_nn (1971278393/5000000000) (788523751/2000000000) pt137.2 hd10.1 (by norm_num)) (imul_nx (-51525021/10000000000) (51525021/10000000000) pt137.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2710866783/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2649715303/10000000000) := imul_px (-2710866783/10000000000) (-2649715303/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (28115259/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1175368033/10000000000) := imul_nn (28115259/250000000) (1175368033/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (897304789/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (567216987/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (5902090401/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30013777879/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (745473/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (748543/262144) := imul_nn (745473/262144) (748543/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1459/512) (1535/262144) (by norm_num) hx11
  have hc11 : (-9593604039/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4779864573/5000000000) := cos_encl2 _ (1459/512) (isub (-9593604039/10000000000) (-4779864573/5000000000) (imul_py (-2394187171/2500000000) (-9576584501/10000000000) pt138.1 hd11.1 (by norm_num)) (imul_px (-3371071/2000000000) (3371071/2000000000) pt138.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2822394681/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2934598491/10000000000) := sin_encl2 _ (1459/512) (iadd (2822394681/10000000000) (2934598491/10000000000) (imul_nn (2878471911/10000000000) (2878521261/10000000000) pt138.2 hd11.1 (by norm_num)) (imul_nx (-5607723/1000000000) (5607723/1000000000) pt138.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-670937647/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2624639219/10000000000) := imul_px (-670937647/2500000000) (-2624639219/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (38744653/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (820935531/10000000000) := imul_nn (38744653/500000000) (820935531/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-88914101/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-355771271/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (6057069013/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3083471341/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3089819/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3102309/1048576) := imul_nn (3089819/1048576) (3102309/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6047/2048) (6245/1048576) (by norm_num) hx12
  have hc12 : (-9833195603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9810647819/10000000000) := cos_encl2 _ (6047/2048) (isub (-9833195603/10000000000) (-9810647819/10000000000) (imul_py (-9822008809/10000000000) (-9821834613/10000000000) pt139.1 hd12.1 (by norm_num)) (imul_px (-5593397/5000000000) (5593397/5000000000) pt139.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (363960989/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1936832059/10000000000) := sin_encl2 _ (6047/2048) (iadd (363960989/2000000000) (1936832059/10000000000) (imul_nn (375660369/2000000000) (1878335159/10000000000) pt139.2 hd12.1 (by norm_num)) (imul_nx (-584969/100000000) (584969/100000000) pt139.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-262651489/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2570107527/10000000000) := imul_px (-262651489/1000000000) (-2570107527/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (476736549/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (103468261/2000000000) := imul_nn (476736549/10000000000) (103468261/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-35156559/100000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1462939399/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (15381040807/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6270410943/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3189569/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3202239/1048576) := imul_nn (3189569/1048576) (3202239/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3121/1024) (6335/1048576) (by norm_num) hx13
  have hc13 : (-2490437577/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4975129201/5000000000) := cos_encl2 _ (3121/1024) (isub (-2490437577/2500000000) (-4975129201/5000000000) (imul_py (-1991219041/2000000000) (-1991182701/2000000000) pt140.1 hd13.1 (by norm_num)) (imul_px (-5655103/10000000000) (5655103/10000000000) pt140.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (175174303/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (996188631/10000000000) := sin_encl2 _ (3121/1024) (iadd (175174303/2000000000) (996188631/10000000000) (imul_nn (936021531/10000000000) (187207723/2000000000) pt140.2 hd13.1 (by norm_num)) (imul_nx (-234961/39062500) (234961/39062500) pt140.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1275039231/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1248300099/5000000000) := imul_px (-1275039231/5000000000) (-1248300099/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (219763237/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (498069/19531250) := imul_nn (219763237/10000000000) (498069/19531250) hp13 hs13 (by norm_num)
  have hS13 : (-3032867181/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1355619749/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (30981844851/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (31607066043/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (410171/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (411845/131072) := imul_nn (410171/131072) (411845/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3211/1024) (837/131072) (by norm_num) hx14
  have hc14 : (-10000202459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9999251373/10000000000) := cos_encl2 _ (3211/1024) (isub (-10000202459/10000000000) (-9999251373/10000000000) (imul_py (-9999828861/10000000000) (-9999624971/10000000000) pt141.1 hd14.1 (by norm_num)) (imul_px (-186799/5000000000) (186799/5000000000) pt141.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-2676903/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (30590317/2500000000) := sin_encl2 _ (3211/1024) (iadd (-2676903/5000000000) (30590317/2500000000) (imul_nn (29251567/5000000000) (7313041/1250000000) pt141.2 hd14.1 (by norm_num)) (imul_nx (-3192847/500000000) (3192847/500000000) pt141.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2461095807/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1205320717/5000000000) := imul_px (-2461095807/10000000000) (-1205320717/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1317597/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (30113671/10000000000) := imul_px (-1317597/10000000000) (30113671/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-8526830169/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-783312043/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (15490263627/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (15818589857/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3367265/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3380895/1048576) := imul_nn (3367265/1048576) (3380895/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3295/1024) (6815/1048576) (by norm_num) hx15
  have hc15 : (-1995188579/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-311432483/312500000) := cos_encl2 _ (3295/1024) (isub (-1995188579/2000000000) (-311432483/312500000) (imul_py (-1246374559/1250000000) (-9970785879/10000000000) pt142.1 hd15.1 (by norm_num)) (imul_nx (-4946423/10000000000) (4946423/10000000000) pt142.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-206468899/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-348125357/5000000000) := sin_encl2 _ (3295/1024) (iadd (-206468899/2500000000) (-348125357/5000000000) (imul_py (-761071193/10000000000) (-761055117/10000000000) pt142.2 hd15.1 (by norm_num)) (imul_nx (-64804403/10000000000) (64804403/10000000000) pt142.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2366768373/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2314871881/10000000000) := imul_px (-2366768373/10000000000) (-2314871881/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-6123031/312500000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-161725583/10000000000) := imul_px (-6123031/312500000) (-161725583/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-5446799271/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10147992311/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (15392295131/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (31475454131/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3447459/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3461469/1048576) := imul_nn (3447459/1048576) (3461469/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6747/2048) (7005/1048576) (by norm_num) hx16
  have hc16 : (-9893596251/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2468258519/2500000000) := cos_encl2 _ (6747/2048) (isub (-9893596251/10000000000) (-2468258519/2500000000) (imul_py (-2470856359/2500000000) (-9883204891/10000000000) pt143.1 hd16.1 (by norm_num)) (imul_nx (-2034163/2000000000) (2034163/2000000000) pt143.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1588491763/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-728202783/5000000000) := sin_encl2 _ (6747/2048) (iadd (-1588491763/10000000000) (-728202783/5000000000) (imul_py (-380616413/2500000000) (-1522431677/10000000000) pt143.2 hd16.1 (by norm_num)) (imul_nx (-66026111/10000000000) (66026111/10000000000) pt143.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1134059141/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2214901377/10000000000) := imul_px (-1134059141/5000000000) (-2214901377/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-182081779/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-326727799/10000000000) := imul_px (-182081779/5000000000) (-326727799/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1645214603/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-1545361711/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (1901276669/625000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (7787181583/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3523229/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3537251/1048576) := imul_nn (3523229/1048576) (3537251/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6895/2048) (7011/1048576) (by norm_num) hx17
  have hc17 : (-9762627569/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4866280533/5000000000) := cos_encl2 _ (6895/2048) (isub (-9762627569/10000000000) (-4866280533/5000000000) (imul_py (-4873851631/5000000000) (-9747485373/10000000000) pt144.1 hd17.1 (by norm_num)) (imul_nx (-14924307/10000000000) (14924307/10000000000) pt144.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1148638799/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2166877307/10000000000) := sin_encl2 _ (6895/2048) (iadd (-1148638799/5000000000) (-2166877307/10000000000) (imul_py (-174383/781250) (-446410501/2000000000) pt144.2 hd17.1 (by norm_num)) (imul_nx (-32587599/5000000000) (32587599/5000000000) pt144.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1083580101/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-528296737/2500000000) := imul_px (-1083580101/5000000000) (-528296737/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-509961949/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-94096853/2000000000) := imul_px (-509961949/10000000000) (-94096853/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-7664438513/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-3619020159/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (5982092951/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (30678242067/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (898575/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (902129/262144) := imul_nn (898575/262144) (902129/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3517/1024) (1777/262144) (by norm_num) hx18
  have hc18 : (-959345883/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4777042207/5000000000) := cos_encl2 _ (3517/1024) (isub (-959345883/1000000000) (-4777042207/5000000000) (imul_py (-1914776321/2000000000) (-9573661639/10000000000) pt145.1 hd18.1 (by norm_num)) (imul_nx (-783089/400000000) (783089/400000000) pt145.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1476470701/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-176442361/625000000) := sin_encl2 _ (3517/1024) (iadd (-1476470701/5000000000) (-176442361/625000000) (imul_py (-2888042767/10000000000) (-2887976411/10000000000) pt145.2 hd18.1 (by norm_num)) (imul_nx (-12979727/2000000000) (12979727/2000000000) pt145.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1032956391/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2011492413/10000000000) := imul_px (-1032956391/5000000000) (-2011492413/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-635904057/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-594363549/10000000000) := imul_px (-635904057/10000000000) (-594363549/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-1087174363/625000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16487573049/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (14637280349/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (15041939259/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (457693/131072) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (459555/131072) := imul_nn (457693/131072) (459555/131072) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3583/1024) (931/131072) (by norm_num) hx19
  have hc19 : (-9392839071/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-467145033/500000000) := cos_encl2 _ (3583/1024) (isub (-9392839071/10000000000) (-467145033/500000000) (imul_py (-374719521/400000000) (-4683875853/5000000000) pt146.1 hd19.1 (by norm_num)) (imul_nx (-12425523/5000000000) (12425523/5000000000) pt146.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-142609041/400000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3432056757/10000000000) := sin_encl2 _ (3583/1024) (iadd (-142609041/400000000) (-3432056757/10000000000) (imul_py (-3498685521/10000000000) (-3498597261/10000000000) pt146.2 hd19.1 (by norm_num)) (imul_nx (-8317563/1250000000) (8317563/1250000000) pt146.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1965437889/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-59703987/312500000) := imul_px (-1965437889/10000000000) (-59703987/312500000) hp19 hc19 (by norm_num)
  have hi19 : (-746018351/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-87727561/1250000000) := imul_px (-746018351/10000000000) (-87727561/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-19360227697/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18398100633/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (28528542347/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2938205803/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3724905/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3740055/1048576) := imul_nn (3724905/1048576) (3740055/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3645/1024) (7575/1048576) (by norm_num) hx20
  have hc20 : (-573027533/625000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9109555063/10000000000) := cos_encl2 _ (3645/1024) (isub (-573027533/625000000) (-9109555063/10000000000) (imul_py (-9139117033/10000000000) (-4569439279/5000000000) pt147.1 hd20.1 (by norm_num)) (imul_nx (-5864699/2000000000) (5864699/2000000000) pt147.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1031288043/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3993002773/10000000000) := sin_encl2 _ (3645/1024) (iadd (-1031288043/2500000000) (-3993002773/10000000000) (imul_py (-63423913/156250000) (-4059024513/10000000000) pt147.2 hd20.1 (by norm_num)) (imul_nx (-3301087/500000000) (3301087/500000000) pt147.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-933455401/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-181200927/1000000000) := imul_px (-933455401/5000000000) (-181200927/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-839978307/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-794260311/10000000000) := imul_px (-839978307/10000000000) (-794260311/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-21227138499/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20210109903/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (692214101/250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (28587797719/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3785849/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3800967/1048576) := imul_nn (3785849/1048576) (3800967/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7409/2048) (7559/1048576) (by norm_num) hx21
  have hc21 : (-1115125823/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8854699357/10000000000) := cos_encl2 _ (7409/2048) (isub (-1115125823/1250000000) (-8854699357/10000000000) (imul_py (-4443984221/5000000000) (-8887737499/10000000000) pt148.1 hd21.1 (by norm_num)) (imul_nx (-16519071/5000000000) (16519071/5000000000) pt148.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-929417153/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1129705769/2500000000) := sin_encl2 _ (7409/2048) (iadd (-929417153/2000000000) (-1129705769/2500000000) (imul_py (-4583013963/10000000000) (-2291447439/5000000000) pt148.2 hd21.1 (by norm_num)) (imul_nx (-32035901/5000000000) (32035901/5000000000) pt148.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-885024297/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1715594517/10000000000) := imul_px (-885024297/5000000000) (-1715594517/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-230511197/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-875520193/10000000000) := imul_px (-230511197/2500000000) (-875520193/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-22997187093/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1096285221/500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (6691629813/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (13856138763/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (1921741/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1929523/524288) := imul_nn (1921741/524288) (1929523/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3761/1024) (3891/524288) (by norm_num) hx22
  have hc22 : (-8659298373/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4291931761/5000000000) := cos_encl2 _ (3761/1024) (isub (-8659298373/10000000000) (-4291931761/5000000000) (imul_py (-4310849833/5000000000) (-8621462229/10000000000) pt149.1 hd22.1 (by norm_num)) (imul_nx (-37598707/10000000000) (37598707/10000000000) pt149.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-160318039/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5002065949/10000000000) := sin_encl2 _ (3761/1024) (iadd (-160318039/312500000) (-5002065949/10000000000) (imul_py (-5066191359/10000000000) (-2533025919/5000000000) pt149.2 hd22.1 (by norm_num)) (imul_nx (-63985889/10000000000) (63985889/10000000000) pt149.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1676181057/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1621932287/10000000000) := imul_px (-1676181057/10000000000) (-1621932287/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-124131101/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-945146931/10000000000) := imul_px (-124131101/1250000000) (-945146931/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-493467363/200000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-23547636707/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (6443367611/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (5353426119/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (1949565/524288) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (1957507/524288) := imul_nn (1949565/524288) (1957507/524288) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7631/2048) (3971/524288) (by norm_num) hx23
  have hc23 : (-4190886911/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1037244003/1250000000) := cos_encl2 _ (7631/2048) (isub (-4190886911/5000000000) (-1037244003/1250000000) (imul_py (-8339982533/10000000000) (-8339743313/10000000000) pt150.1 hd23.1 (by norm_num)) (imul_nx (-41791289/10000000000) (41791289/10000000000) pt150.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1116167707/2000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2727172427/5000000000) := sin_encl2 _ (7631/2048) (iadd (-1116167707/2000000000) (-2727172427/5000000000) (imul_py (-1379417707/2500000000) (-5517512561/10000000000) pt150.2 hd23.1 (by norm_num)) (imul_nx (-63167707/10000000000) (63167707/10000000000) pt150.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-792297741/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-191348127/1250000000) := imul_px (-792297741/5000000000) (-191348127/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-1055071601/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1006203621/10000000000) := imul_px (-1055071601/10000000000) (-1006203621/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-1641122727/625000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-25078421723/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (24718398843/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (12880463487/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (987985/262144) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (991919/262144) := imul_nn (987985/262144) (991919/262144) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3867/1024) (1967/262144) (by norm_num) hx24
  have hc24 : (-4048274843/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4003665993/5000000000) := cos_encl2 _ (3867/1024) (isub (-4048274843/5000000000) (-4003665993/5000000000) (imul_py (-322082167/400000000) (-8051827497/10000000000) pt151.1 hd24.1 (by norm_num)) (imul_nx (-44495511/10000000000) (44495511/10000000000) pt151.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-5849979/9765625) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2934687113/5000000000) := sin_encl2 _ (3867/1024) (iadd (-5849979/9765625) (-2934687113/5000000000) (imul_py (-592995983/1000000000) (-1482448223/2500000000) pt151.2 hd24.1 (by norm_num)) (imul_nx (-30209333/5000000000) (30209333/5000000000) pt151.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-748226513/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1443668003/10000000000) := imul_px (-748226513/5000000000) (-1443668003/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-221435559/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-8465669/80000000) := imul_px (-221435559/2000000000) (-8465669/80000000) hp24 hs24 (by norm_num)
  have hS24 : (-13877208329/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-13261044863/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (2951402631/1250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (24702718349/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (4002351/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4018641/1048576) := imul_nn (4002351/1048576) (4018641/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7833/2048) (8145/1048576) (by norm_num) hx25
  have hc25 : (-7805137003/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3853421023/5000000000) := cos_encl2 _ (7833/2048) (isub (-7805137003/10000000000) (-3853421023/5000000000) (imul_py (-193902663/250000000) (-7755872529/10000000000) pt152.1 hd25.1 (by norm_num)) (imul_nx (-49030483/10000000000) (49030483/10000000000) pt152.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6372363191/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6251678897/10000000000) := sin_encl2 _ (7833/2048) (iadd (-6372363191/10000000000) (-6251678897/10000000000) (imul_py (-3156058129/5000000000) (-631192583/1000000000) pt152.2 hd25.1 (by norm_num)) (imul_nx (-60246933/10000000000) (60246933/10000000000) pt152.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1411644389/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1359249031/10000000000) := imul_px (-1411644389/10000000000) (-1359249031/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-144063947/1250000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1102603171/10000000000) := imul_px (-144063947/1250000000) (-1102603171/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-29166061047/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-27881338757/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (701834671/312500000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (11800057589/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2971773/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (4051591/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4067705/1048576) := imul_nn (4051591/1048576) (4067705/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7929/2048) (8057/1048576) (by norm_num) hx26
  have hc26 : (-60024439/80000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1850088717/2500000000) := cos_encl2 _ (7929/2048) (isub (-60024439/80000000) (-1850088717/2500000000) (imul_py (-7451814861/10000000000) (-3725797441/5000000000) pt153.1 hd26.1 (by norm_num)) (imul_nx (-25620007/5000000000) (25620007/5000000000) pt153.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1681468777/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6611162423/10000000000) := sin_encl2 _ (7929/2048) (iadd (-1681468777/2500000000) (-6611162423/10000000000) (imul_py (-1333723439/2000000000) (-416776271/625000000) pt153.2 hd26.1 (by norm_num)) (imul_nx (-57257913/10000000000) (57257913/10000000000) pt153.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-132902717/1000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-638944509/5000000000) := imul_px (-132902717/1000000000) (-638944509/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (-297841043/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1141611721/10000000000) := imul_px (-297841043/2500000000) (-1141611721/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-30495088217/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-1166369111/400000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (212673453/100000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (22458503457/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (182049/1048576) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (4098523/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4114981/1048576) := imul_nn (4098523/1048576) (4114981/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (8021/2048) (8229/1048576) (by norm_num) hx27
  have hc27 : (-899967317/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7089704029/10000000000) := cos_encl2 _ (8021/2048) (isub (-899967317/1250000000) (-7089704029/10000000000) (imul_py (-1786207823/2500000000) (-7144611273/10000000000) pt154.1 hd27.1 (by norm_num)) (imul_nx (-13726811/2500000000) (13726811/2500000000) pt154.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1763149451/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3470120069/5000000000) := sin_encl2 _ (8021/2048) (iadd (-1763149451/2500000000) (-3470120069/5000000000) (imul_py (-6996526697/10000000000) (-1399262249/2000000000) pt154.2 hd27.1 (by norm_num)) (imul_nx (-56071107/10000000000) (56071107/10000000000) pt154.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1249985887/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1199591043/10000000000) := imul_px (-1249985887/10000000000) (-1199591043/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-612219991/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-293575369/2500000000) := imul_px (-612219991/5000000000) (-293575369/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (-3968134263/1250000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-15179409409/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (10021452659/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (21284201981/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (357131/2097152) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (4143489/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4160127/1048576) := imul_nn (4143489/1048576) (4160127/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8109/2048) (8319/1048576) (by norm_num) hx28
  have hc28 : (-1723897109/2500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3389795189/5000000000) := cos_encl2 _ (8109/2048) (isub (-1723897109/2500000000) (-3389795189/5000000000) (imul_py (-6837697003/10000000000) (-6837481811/10000000000) pt155.1 hd28.1 (by norm_num)) (imul_nx (-57891433/10000000000) (57891433/10000000000) pt155.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3675613237/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3621250747/5000000000) := sin_encl2 _ (8109/2048) (iadd (-3675613237/5000000000) (-3621250747/5000000000) (imul_py (-7296978807/10000000000) (-7296749161/10000000000) pt155.2 hd28.1 (by norm_num)) (imul_nx (-54247667/10000000000) (54247667/10000000000) pt155.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-46970909/400000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-28121239/250000000) := imul_px (-46970909/400000000) (-28121239/250000000) hp28 hc28 (by norm_num)
  have hi28 : (-250372969/2000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-600827201/5000000000) := imul_px (-250372969/2000000000) (-600827201/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-32919346829/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-15741834189/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (18791040473/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (20082547579/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (350535/2097152) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (4187385/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4204295/1048576) := imul_nn (4187385/1048576) (4204295/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8195/2048) (8455/1048576) (by norm_num) hx29
  have hc29 : (-1317288749/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-404001911/625000000) := cos_encl2 _ (8195/2048) (isub (-1317288749/2000000000) (-404001911/625000000) (imul_py (-3262671613/5000000000) (-1305026219/2000000000) pt156.1 hd29.1 (by norm_num)) (imul_nx (-61100519/10000000000) (61100519/10000000000) pt156.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1526041519/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7524729443/10000000000) := sin_encl2 _ (8195/2048) (iadd (-1526041519/2000000000) (-7524729443/10000000000) (imul_py (-947198961/1250000000) (-151546907/200000000) pt156.2 hd29.1 (by norm_num)) (imul_nx (-52615907/10000000000) (52615907/10000000000) pt156.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-550455823/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-131549487/1250000000) := imul_px (-550455823/5000000000) (-131549487/1250000000) hp29 hc29 (by norm_num)
  have hi29 : (-318843701/2500000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-612543079/5000000000) := imul_px (-318843701/2500000000) (-612543079/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-1360810339/400000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-16268032137/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (17515665669/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (18857461421/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (167625/1048576) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1377113/8388608) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (2114693/524288) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (2123131/524288) := imul_nn (2114693/524288) (2123131/524288) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8277/2048) (4219/524288) (by norm_num) hx30
  have hc30 : (-1569956383/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6153562861/10000000000) := cos_encl2 _ (8277/2048) (isub (-1569956383/2500000000) (-6153562861/10000000000) (imul_py (-6216794841/10000000000) (-388537097/625000000) pt157.1 hd30.1 (by norm_num)) (imul_nx (-63030691/10000000000) (63030691/10000000000) pt157.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3941372299/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7782436601/10000000000) := sin_encl2 _ (8277/2048) (iadd (-3941372299/5000000000) (-7782436601/10000000000) (imul_py (-1958179351/2500000000) (-1566492759/2000000000) pt157.2 hd30.1 (by norm_num)) (imul_nx (-25013597/5000000000) (25013597/5000000000) pt157.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1030925439/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-19674129/200000000) := imul_px (-1030925439/10000000000) (-19674129/200000000) hp30 hc30 (by norm_num)
  have hi30 : (-647034053/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1244097647/10000000000) := imul_px (-647034053/5000000000) (-1244097647/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-17525591957/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-8379942681/2500000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (16221597563/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (8806681887/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1317505/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (338333/2097152) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4270319/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4287249/1048576) := imul_nn (4270319/1048576) (4287249/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8357/2048) (8465/1048576) (by norm_num) hx31
  have hc31 : (-597130877/1000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5840828147/10000000000) := cos_encl2 _ (8357/2048) (isub (-597130877/1000000000) (-5840828147/10000000000) (imul_py (-5906164687/10000000000) (-590597223/1000000000) pt158.1 hd31.1 (by norm_num)) (imul_nx (-65144083/10000000000) (65144083/10000000000) pt158.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-8117203669/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-4010790759/5000000000) := sin_encl2 _ (8357/2048) (iadd (-8117203669/10000000000) (-4010790759/5000000000) (imul_py (-8069524069/10000000000) (-4034630559/5000000000) pt158.2 hd31.1 (by norm_num)) (imul_nx (-119199/25000000) (119199/25000000) pt158.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-963349729/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-14333651/156250000) := imul_px (-963349729/10000000000) (-14333651/156250000) hp31 hc31 (by norm_num)
  have hi31 : (-1309546409/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-157482531/1250000000) := imul_px (-1309546409/10000000000) (-157482531/1250000000) hp31 hs31 (by norm_num)
  have hS31 : (-36014533643/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-8609281097/2500000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (7456025577/5000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (8176751763/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2590297/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2661395/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (1077395/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1081709/262144) := imul_nn (1077395/262144) (1081709/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (4217/1024) (2157/262144) (by norm_num) hx32
  have hc32 : (-5666845319/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1106059843/2000000000) := cos_encl2 _ (4217/1024) (isub (-5666845319/10000000000) (-1106059843/2000000000) (imul_py (-699833379/1250000000) (-2799238751/5000000000) pt159.1 hd32.1 (by norm_num)) (imul_nx (-68178287/10000000000) (68178287/10000000000) pt159.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-2082973607/2500000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8239478883/10000000000) := sin_encl2 _ (4217/1024) (iadd (-2082973607/2500000000) (-8239478883/10000000000) (imul_py (-1035728363/1250000000) (-8285546407/10000000000) pt159.2 hd32.1 (by norm_num)) (imul_nx (-11516881/2500000000) (11516881/2500000000) pt159.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-449470097/5000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-853843537/10000000000) := imul_px (-449470097/5000000000) (-853843537/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1321700941/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-636061949/5000000000) := imul_px (-1321700941/10000000000) (-636061949/5000000000) hp32 hs32 (by norm_num)
  have hS32 : (-36913473837/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-1411638717/400000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (13590350213/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (3770344907/2500000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (636921/4194304) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1309121/8388608) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (4347963/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4365253/1048576) := imul_nn (4347963/1048576) (4365253/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8509/2048) (8645/1048576) (by norm_num) hx33
  have hc33 : (-1072300367/2000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5221408379/10000000000) := cos_encl2 _ (8509/2048) (isub (-1072300367/2000000000) (-5221408379/10000000000) (imul_py (-5291545027/10000000000) (-5291365187/10000000000) pt160.1 hd33.1 (by norm_num)) (imul_nx (-8744601/1250000000) (8744601/1250000000) pt160.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-8528881151/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-844134033/1000000000) := sin_encl2 _ (8509/2048) (iadd (-8528881151/10000000000) (-844134033/1000000000) (imul_py (-8485254931/10000000000) (-169699331/200000000) pt160.2 hd33.1 (by norm_num)) (imul_nx (-2181311/500000000) (2181311/500000000) pt160.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-209178169/2500000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-396445351/5000000000) := imul_px (-209178169/2500000000) (-396445351/5000000000) hp33 hc33 (by norm_num)
  have hi33 : (-665505971/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-320462401/2500000000) := imul_px (-665505971/5000000000) (-320462401/2500000000) hp33 hs33 (by norm_num)
  have hS33 : (-37750186513/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-36083858627/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (12259338271/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (1724941253/1250000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2507013/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (1288523/8388608) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (2192595/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2201389/524288) := imul_nn (2192595/524288) (2201389/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4291/1024) (4397/524288) (by norm_num) hx34
  have hc34 : (-5058493791/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-4912920769/10000000000) := cos_encl2 _ (4291/1024) (isub (-5058493791/10000000000) (-4912920769/10000000000) (imul_py (-99715899/200000000) (-498561961/1000000000) pt161.1 hd34.1 (by norm_num)) (imul_nx (-72698841/10000000000) (72698841/10000000000) pt161.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8710253737/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8626321031/10000000000) := sin_encl2 _ (4291/1024) (iadd (-8710253737/10000000000) (-8626321031/10000000000) (imul_py (-8668439809/10000000000) (-8668134959/10000000000) pt161.2 hd34.1 (by norm_num)) (imul_nx (-5226741/1250000000) (5226741/1250000000) pt161.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-777004433/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-18353397/250000000) := imul_px (-777004433/10000000000) (-18353397/250000000) hp34 hc34 (by norm_num)
  have hi34 : (-334482261/2500000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1289027867/10000000000) := imul_px (-334482261/2500000000) (-1289027867/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-19263595473/5000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-36817994507/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (10921409227/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (12510502157/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2468143/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (39651/262144) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (4420935/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4438713/1048576) := imul_nn (4420935/1048576) (4438713/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (2163/512) (8889/1048576) (by norm_num) hx35
  have hc35 : (-952308329/2000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4611602007/10000000000) := cos_encl2 _ (2163/512) (isub (-952308329/2000000000) (-4611602007/10000000000) (imul_py (-2343328013/5000000000) (-2343243813/5000000000) pt162.1 hd35.1 (by norm_num)) (imul_nx (-74885619/10000000000) (74885619/10000000000) pt162.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8873486353/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1758741879/2000000000) := sin_encl2 _ (2163/512) (iadd (-8873486353/10000000000) (-1758741879/2000000000) (imul_py (-441687829/500000000) (-138022487/156250000) pt162.2 hd35.1 (by norm_num)) (imul_nx (-39729773/10000000000) (39729773/10000000000) pt162.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-45013401/625000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-339212811/5000000000) := imul_px (-45013401/625000000) (-339212811/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1342173033/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-258733419/2000000000) := imul_px (-1342173033/10000000000) (-258733419/2000000000) hp35 hs35 (by norm_num)
  have hS35 : (-19623702681/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-37496420129/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (4789618097/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (5608417531/5000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2430945/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2499969/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (4456269/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4474035/1048576) := imul_nn (4456269/1048576) (4474035/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8721/2048) (8883/1048576) (by norm_num) hx36
  have hc36 : (-4462560959/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4310143563/10000000000) := cos_encl2 _ (8721/2048) (isub (-4462560959/10000000000) (-4310143563/10000000000) (imul_py (-4386430961/10000000000) (-4386273561/10000000000) pt163.1 hd36.1 (by norm_num)) (imul_nx (-38064999/5000000000) (38064999/5000000000) pt163.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-9023773171/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4474565749/5000000000) := sin_encl2 _ (8721/2048) (iadd (-9023773171/10000000000) (-4474565749/5000000000) (imul_py (-8986613569/10000000000) (-89862911/100000000) pt163.2 hd36.1 (by norm_num)) (imul_nx (-18579801/5000000000) (18579801/5000000000) pt163.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-664965157/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-312260447/5000000000) := imul_px (-664965157/10000000000) (-312260447/5000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1344630313/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-259337979/2000000000) := imul_px (-1344630313/10000000000) (-259337979/2000000000) hp36 hs36 (by norm_num)
  have hS36 : (-39912370519/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-38120941023/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (8234605881/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (9920145167/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (299413/2097152) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (615961/4194304) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (4490341/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4508571/1048576) := imul_nn (4490341/1048576) (4508571/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (2197/512) (9115/1048576) (by norm_num) hx37
  have hc37 : (-833892869/2000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-1002665599/2500000000) := cos_encl2 _ (2197/512) (isub (-833892869/2000000000) (-1002665599/2500000000) (imul_py (-2045070319/5000000000) (-4089986103/10000000000) pt164.1 hd37.1 (by norm_num)) (imul_nx (-79323707/10000000000) (79323707/10000000000) pt164.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-9160835329/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-9089381487/10000000000) := sin_encl2 _ (2197/512) (iadd (-9160835329/10000000000) (-9089381487/10000000000) (imul_py (-4562640397/5000000000) (-4562468011/5000000000) pt164.2 hd37.1 (by norm_num)) (imul_nx (-7110907/2000000000) (7110907/2000000000) pt164.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-122462627/2000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-572607259/10000000000) := imul_px (-122462627/2000000000) (-572607259/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1345328639/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-648851151/5000000000) := imul_px (-1345328639/10000000000) (-648851151/5000000000) hp37 hs37 (by norm_num)
  have hS37 : (-20262341827/5000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-19346774141/5000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (3444638621/5000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (1724488573/2000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (590279/4194304) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2429183/16777216) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (565383/131072) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (567673/131072) := imul_nn (565383/131072) (567673/131072) hT hL38 (by norm_num)
  have hd38 := dtrig _ (2213/512) (1145/131072) (by norm_num) hx38
  have hc38 : (-485477229/1250000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-744417431/2000000000) := cos_encl2 _ (2213/512) (isub (-485477229/1250000000) (-744417431/2000000000) (imul_py (-475378131/1250000000) (-3802879939/10000000000) pt165.1 hd38.1 (by norm_num)) (imul_nx (-5049549/625000000) (5049549/625000000) pt165.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-2320460867/2500000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-9215046733/10000000000) := sin_encl2 _ (2213/512) (iadd (-2320460867/2500000000) (-9215046733/10000000000) (imul_py (-4624310773/5000000000) (-1849653731/2000000000) pt165.2 hd38.1 (by norm_num)) (imul_nx (-16610961/5000000000) (16610961/5000000000) pt165.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-22493611/400000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-523822279/10000000000) := imul_px (-22493611/400000000) (-523822279/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1343923591/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1296865599/10000000000) := imul_px (-1343923591/10000000000) (-1296865599/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-41087023929/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-39217370561/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (5545353651/10000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (3662788633/5000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2328285/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (598973/4194304) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (4555805/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4574179/1048576) := imul_nn (4555805/1048576) (4574179/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (2229/512) (9187/1048576) (by norm_num) hx39
  have hc39 : (-359422831/1000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-214376789/625000000) := cos_encl2 _ (2229/512) (isub (-359422831/1000000000) (-214376789/625000000) (imul_py (-3512195869/10000000000) (-702412213/2000000000) pt166.1 hd39.1 (by norm_num)) (imul_nx (-82032441/10000000000) (82032441/10000000000) pt166.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-9393702949/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-233295001/250000000) := sin_encl2 _ (2229/512) (iadd (-9393702949/10000000000) (-233295001/250000000) (imul_py (-374517247/400000000) (-4681285907/5000000000) pt166.2 hd39.1 (by norm_num)) (imul_nx (-15385887/5000000000) (15385887/5000000000) pt166.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-513278417/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-476007711/10000000000) := imul_px (-513278417/10000000000) (-476007711/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-1341479883/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-323758871/2500000000) := imul_px (-1341479883/10000000000) (-323758871/2500000000) hp39 hs39 (by norm_num)
  have hS39 : (-20800151173/5000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-1240418071/312500000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (525484221/1250000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (3015270891/5000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (2296725/16777216) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2363883/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (2293513/524288) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (2302711/524288) := imul_nn (2293513/524288) (2302711/524288) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8977/2048) (4599/524288) (by norm_num) hx40
  have hc40 : (-1657407327/5000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-3148666839/10000000000) := cos_encl2 _ (8977/2048) (isub (-1657407327/5000000000) (-3148666839/10000000000) (imul_py (-807950729/2500000000) (-3231678577/10000000000) pt167.1 hd40.1 (by norm_num)) (imul_nx (-41505869/5000000000) (41505869/5000000000) pt167.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9491723171/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4717330501/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491723171/10000000000) (-4717330501/5000000000) (imul_py (-946337413/1000000000) (-9463010043/10000000000) pt167.2 hd40.1 (by norm_num)) (imul_nx (-28349041/10000000000) (28349041/10000000000) pt167.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-467052103/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-431038251/10000000000) := imul_px (-467052103/10000000000) (-431038251/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-133736867/1000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-51662497/400000000) := imul_px (-133736867/1000000000) (-51662497/400000000) hp40 hs40 (by norm_num)
  have hS40 : (-42067354449/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-40124416523/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (1433252549/5000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (4738979357/10000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (566589/4194304) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (583269/4194304) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (2308819/524288) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (2318125/524288) := imul_nn (2308819/524288) (2318125/524288) hT hL41 (by norm_num)
  have hd41 := dtrig _ (9037/2048) (4653/524288) (by norm_num) hx41
  have hc41 : (-3037999011/10000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-2868301577/10000000000) := cos_encl2 _ (9037/2048) (isub (-3037999011/10000000000) (-2868301577/10000000000) (imul_py (-1476604223/5000000000) (-1476546071/5000000000) pt168.1 hd41.1 (by norm_num)) (imul_nx (-16958113/2000000000) (16958113/2000000000) pt168.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9580190773/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-4763697849/5000000000) := sin_encl2 _ (9037/2048) (iadd (-9580190773/10000000000) (-4763697849/5000000000) (imul_py (-9553981363/10000000000) (-2388401277/2500000000) pt168.2 hd41.1 (by norm_num)) (imul_nx (-2620941/1000000000) (2620941/1000000000) pt168.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-105617681/2500000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-193732753/5000000000) := imul_px (-105617681/2500000000) (-193732753/5000000000) hp41 hc41 (by norm_num)
  have hi41 : (-666121041/5000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-160876441/1250000000) := imul_px (-666121041/5000000000) (-160876441/1250000000) hp41 hs41 (by norm_num)
  have hS41 : (-42489825173/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-40511882029/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (191782877/1250000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (3451967829/10000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (1118553/8388608) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2303399/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (2323981/524288) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (2333171/524288) := imul_nn (2323981/524288) (2333171/524288) hT hL42 (by norm_num)
  have hd42 := dtrig _ (1137/256) (4595/524288) (by norm_num) hx42
  have hc42 : (-690307197/2500000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-2592237099/10000000000) := cos_encl2 _ (1137/256) (isub (-690307197/2500000000) (-2592237099/10000000000) (imul_py (-2676784347/10000000000) (-133834077/500000000) pt169.1 hd42.1 (by norm_num)) (imul_nx (-84444441/10000000000) (84444441/10000000000) pt169.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9658543113/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-9611252959/10000000000) := sin_encl2 _ (1137/256) (iadd (-9658543113/10000000000) (-9611252959/10000000000) (imul_py (-481754153/500000000) (-2408678253/2500000000) pt169.2 hd42.1 (by norm_num)) (imul_nx (-23460053/10000000000) (23460053/10000000000) pt169.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-75819631/2000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-345653841/10000000000) := imul_px (-75819631/2000000000) (-345653841/10000000000) hp42 hc42 (by norm_num)
  have hi42 : (-20719579/156250000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-320395703/2500000000) := imul_px (-20719579/156250000) (-320395703/2500000000) hp42 hs42 (by norm_num)
  have hS42 : (-669826927/156250000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-4085753587/1000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (5205249/250000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (2170385017/10000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (2208909/16777216) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (71087/524288) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (4676961/1048576) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (4695711/1048576) := imul_nn (4676961/1048576) (4695711/1048576) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9153/2048) (9375/1048576) (by norm_num) hx43
  have hc43 : (-498879069/2000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-580186283/2500000000) := cos_encl2 _ (9153/2048) (isub (-498879069/2000000000) (-580186283/2500000000) (imul_py (-2407618353/10000000000) (-601880531/2500000000) pt170.1 hd43.1 (by norm_num)) (imul_nx (-2711781/312500000) (2711781/312500000) pt170.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-9727368041/10000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-302622767/312500000) := sin_encl2 _ (9153/2048) (iadd (-9727368041/10000000000) (-302622767/312500000) (imul_py (-1941168451/2000000000) (-970545433/1000000000) pt170.2 hd43.1 (by norm_num)) (imul_nx (-10762893/5000000000) (10762893/5000000000) pt170.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-338209309/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-305552173/10000000000) := imul_px (-338209309/10000000000) (-305552173/10000000000) hp43 hc43 (by norm_num)
  have hi43 : (-263782277/2000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-318749501/2500000000) := imul_px (-263782277/2000000000) (-318749501/2500000000) hp43 hs43 (by norm_num)
  have hS43 : (-43207132637/10000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-41163088043/10000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (-44428057/400000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (895387013/10000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2181703/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2247171/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (4705603/1048576) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (4724413/1048576) := imul_nn (4705603/1048576) (4724413/1048576) hT hL44 (by norm_num)
  have hd44 := dtrig _ (9209/2048) (9405/1048576) (by norm_num) hx44
  have hc44 : (-2228969833/10000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-2053658613/10000000000) := cos_encl2 _ (9209/2048) (isub (-2228969833/10000000000) (-2053658613/10000000000) (imul_py (-2141357291/10000000000) (-428254231/2000000000) pt171.1 hd44.1 (by norm_num)) (imul_nx (-43806271/5000000000) (43806271/5000000000) pt171.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-611702853/625000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-9748439753/10000000000) := sin_encl2 _ (9209/2048) (iadd (-611702853/625000000) (-9748439753/10000000000) (imul_py (-9768039157/10000000000) (-2441911561/2500000000) pt171.2 hd44.1 (by norm_num)) (imul_nx (-19206491/10000000000) (19206491/10000000000) pt171.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-298552297/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-26705701/1000000000) := imul_px (-298552297/10000000000) (-26705701/1000000000) hp44 hc44 (by norm_num)
  have hi44 : (-262184317/2000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-1267683521/10000000000) := imul_px (-262184317/2000000000) (-1267683521/10000000000) hp44 hs44 (by norm_num)
  have hS44 : (-21752842467/5000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-41430145053/10000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-242162301/1000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (-93074127/2500000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (2155433/16777216) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (1110251/8388608) := rpow_mid 45 (by norm_num) rp173 rp174 h1 h2
  have hx45 : (2366879/524288) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (2376289/524288) := imul_nn (2366879/524288) (2376289/524288) hT hL45 (by norm_num)
  have hd45 := dtrig _ (579/128) (4705/524288) (by norm_num) hx45
  have hc45 : (-1966434929/10000000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-7160289/40000000) := cos_encl2 _ (579/128) (isub (-1966434929/10000000000) (-7160289/40000000) (imul_py (-1878291407/10000000000) (-469553943/2500000000) pt172.1 hd45.1 (by norm_num)) (imul_nx (-44071761/5000000000) (44071761/5000000000) pt172.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-1967774621/2000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-4902382871/5000000000) := sin_encl2 _ (579/128) (iadd (-1967774621/2000000000) (-4902382871/5000000000) (imul_py (-1227752147/1250000000) (-9821621671/10000000000) pt172.2 hd45.1 (by norm_num)) (imul_nx (-16855929/10000000000) (16855929/10000000000) pt172.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-130131027/5000000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-28747177/1250000000) := imul_px (-130131027/5000000000) (-28747177/1250000000) hp45 hc45 (by norm_num)
  have hi45 : (-52087873/400000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-314913923/2500000000) := imul_px (-52087873/400000000) (-314913923/2500000000) hp45 hs45 (by norm_num)
  have hS45 : (-10941486747/2500000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-41660122469/10000000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-744763967/2000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (-8159761/50000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (1065023/8388608) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (1097363/8388608) := rpow_mid 46 (by norm_num) rp176 rp177 h1 h2
  have hx46 : (4760699/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4779909/1048576) := imul_nn (4760699/1048576) (4779909/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (9317/2048) (9605/1048576) (by norm_num) hx46
  have hc46 : (-342778591/2000000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-153305451/1000000000) := cos_encl2 _ (9317/2048) (isub (-342778591/2000000000) (-153305451/1000000000) (imul_py (-1623507789/10000000000) (-405859919/2500000000) pt175.1 hd46.1 (by norm_num)) (imul_nx (-45192583/5000000000) (45192583/5000000000) pt175.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-9882202471/10000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-1231505713/1250000000) := sin_encl2 _ (9317/2048) (iadd (-9882202471/10000000000) (-1231505713/1250000000) (imul_py (-9867331071/10000000000) (-616682319/625000000) pt175.2 hd46.1 (by norm_num)) (imul_nx (-74357/50000000) (74357/50000000) pt175.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-56051097/2500000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-97318787/5000000000) := imul_px (-56051097/2500000000) (-97318787/5000000000) hp46 hc46 (by norm_num)
  have hi46 : (-1292748851/10000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-62541099/500000000) := imul_px (-1292748851/10000000000) (-62541099/500000000) hp46 hs46 (by norm_num)
  have hS46 : (-2749384461/625000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-41854760043/10000000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-2508284343/5000000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (-144138709/500000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (2105495/16777216) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (1084897/8388608) := rpow_mid 47 (by norm_num) rp179 rp180 h1 h2
  have hx47 : (2393917/524288) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (2403523/524288) := imul_nn (2393917/524288) (2403523/524288) hT hL47 (by norm_num)
  have hd47 := dtrig _ (4685/1024) (4803/524288) (by norm_num) hx47
  have hc47 : (-14583861/100000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-319207597/2500000000) := cos_encl2 _ (4685/1024) (isub (-14583861/100000000) (-319207597/2500000000) (imul_py (-1367636939/10000000000) (-1367579549/10000000000) pt178.1 hd47.1 (by norm_num)) (imul_nx (-90749161/10000000000) (90749161/10000000000) pt178.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-396742637/400000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-1978618483/2000000000) := sin_encl2 _ (4685/1024) (iadd (-396742637/400000000) (-1978618483/2000000000) (imul_py (-9906037009/10000000000) (-9905621331/10000000000) pt178.2 hd47.1 (by norm_num)) (imul_nx (-3132229/2500000000) (3132229/2500000000) pt178.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-11788299/625000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-80119371/5000000000) := imul_px (-11788299/625000000) (-80119371/5000000000) hp47 hc47 (by norm_num)
  have hi47 : (-641383077/5000000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-310389051/2500000000) := imul_px (-641383077/5000000000) (-310389051/2500000000) hp47 hs47 (by norm_num)
  have hS47 : (-69029319/15625000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-8402999757/2000000000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (-157483371/250000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (-257770649/625000000) := SI_step 46 hI46 hi47 (by norm_num)
  have e1 := imul_nx (9683144251/5000000000) (207087957/100000000) hM hS47 (by norm_num)
  have e2 := imul_px (-937518193/1250000000) (-305699879/625000000) hT hI47 (by norm_num)
  have e3 := icmul (-554050053/625000000) (-3765610437/5000000000) (((47:ℕ)):ℝ) (by positivity) hr47 (by norm_num)
  have hPR : (300134211/1000000000) ≤ PRe 47 σ t ∧ PRe 47 σ t ≤ (4143188381/5000000000) := iadd (300134211/1000000000) (4143188381/5000000000) (iadd (5933071479/5000000000) (3954399409/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-26300170539/5000000000) (-49827162621/10000000000) hT hS47 (by norm_num)
  have f2 := imul_nx (237632317/1250000000) (2952813207/10000000000) hM hI47 (by norm_num)
  have f3 := icmul (-30145004619/5000000000) (-14588285397/2500000000) (((47:ℕ)):ℝ) (by positivity) hi47 (by norm_num)
  have hPI : (2799987303/10000000000) ≤ PIm 47 σ t ∧ PIm 47 σ t ≤ (8561788081/10000000000) := isub (2799987303/10000000000) (8561788081/10000000000) (isub (-11110630857/2000000000) (-51728221157/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (300134211/1000000000)^2 ≤ PRe 47 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2799987303/10000000000)^2 ≤ PIm 47 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 47 σ t (17/32) (69/128) (381/320) (1084897/8388608) (300134211/1000000000) (2799987303/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp47.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (189/160) ≤ t) (h4 : t ≤ (759/640)) : ZC σ t := by
  refine ⟨26, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (759/640) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp181 rp182 h1 h2
  have hx2 : (858359/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (861961/1048576) := imul_nn (858359/1048576) (861961/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (105/128) (1801/1048576) (by norm_num) hx2
  have hc2 : (1361471053/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3416244247/5000000000) := cos_encl2 _ (105/128) (isub (1361471053/2000000000) (3416244247/5000000000) (imul_nn (6819916849/10000000000) (681992691/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-785099/625000000) (785099/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (114091647/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7325303567/10000000000) := sin_encl2 _ (105/128) (iadd (114091647/156250000) (7325303567/10000000000) (imul_nn (7313579093/10000000000) (3656794941/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2342737/2000000000) (2342737/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4659641839/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (940448473/2000000000) := imul_nn (4659641839/10000000000) (940448473/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (624766819/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2520703313/5000000000) := imul_nn (624766819/1250000000) (2520703313/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14659641839/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2940448473/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (624766819/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2520703313/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp183 rp184 h1 h2
  have hx3 : (1360737/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1366175/1048576) := imul_nn (1360737/1048576) (1366175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2663/2048) (2719/1048576) (by norm_num) hx3
  have hc3 : (1323584389/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2697152733/10000000000) := cos_encl2 _ (2663/2048) (isub (1323584389/5000000000) (2697152733/10000000000) (imul_nn (2672156263/10000000000) (20876291/78125000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4997497/2000000000) (4997497/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4814701849/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4821647081/5000000000) := sin_encl2 _ (2663/2048) (iadd (4814701849/5000000000) (4821647081/5000000000) (imul_nn (9636332731/10000000000) (9636365129/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6929033/10000000000) (6929033/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (181453711/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (745894601/5000000000) := imul_nn (181453711/1250000000) (745894601/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1056096491/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5333684637/10000000000) := imul_nn (1056096491/2000000000) (5333684637/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16111271527/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16194031567/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10278617007/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10375091263/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp185 rp186 h1 h2
  have hx4 : (1716719/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1723921/1048576) := imul_nn (1716719/1048576) (1723921/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (105/64) (3601/1048576) (by norm_num) hx4
  have hc4 : (-91497189/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-331728577/5000000000) := cos_encl2 _ (105/64) (isub (-91497189/1250000000) (-331728577/5000000000) (imul_py (-697719391/10000000000) (-27908611/400000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34258121/10000000000) (34258121/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4986587383/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4989012891/5000000000) := sin_encl2 _ (105/64) (iadd (4986587383/5000000000) (4989012891/5000000000) (imul_nn (9975570861/10000000000) (9975629687/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-479219/2000000000) (479219/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-173348429/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-31085737/1000000000) := imul_px (-173348429/5000000000) (-31085737/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4672848671/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (945206683/2000000000) := imul_nn (4672848671/10000000000) (945206683/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (15764574669/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15883174197/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7475732839/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7550562339/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp187 rp188 h1 h2
  have hx5 : (996607/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1000705/524288) := imul_nn (996607/524288) (1000705/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3901/2048) (2049/524288) (by norm_num) hx5
  have hc5 : (-828765609/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-324119337/1000000000) := cos_encl2 _ (3901/2048) (isub (-828765609/2500000000) (-324119337/1000000000) (imul_py (-3278140421/10000000000) (-655623077/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-7384403/2000000000) (7384403/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4717269523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4730117087/5000000000) := sin_encl2 _ (3901/2048) (iadd (4717269523/5000000000) (4730117087/5000000000) (imul_nn (1889470107/2000000000) (1889484537/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12811489/10000000000) (12811489/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-27844111/200000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1344174187/10000000000) := imul_px (-27844111/200000000) (-1344174187/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1956326329/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (794590797/2000000000) := imul_nn (1956326329/5000000000) (794590797/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (14372369119/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1453900001/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (294751849/156250000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19074078663/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp189 rp190 h1 h2
  have hx6 : (2219097/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2228135/1048576) := imul_nn (2219097/1048576) (2228135/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4343/2048) (4519/1048576) (by norm_num) hx6
  have hc6 : (-5261990241/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5188451399/10000000000) := cos_encl2 _ (4343/2048) (isub (-5261990241/10000000000) (-5188451399/10000000000) (imul_py (-5225245083/10000000000) (-5225196557/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18372579/5000000000) (18372579/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (340145779/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1068595207/1250000000) := sin_encl2 _ (4343/2048) (iadd (340145779/400000000) (1068595207/1250000000) (imul_nn (341046539/400000000) (266445083/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-22519/10000000) (22519/10000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2002986537/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-77901549/400000000) := imul_px (-2002986537/10000000000) (-77901549/400000000) hp6 hc6 (by norm_num)
  have hi6 : (1595965313/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3254102293/10000000000) := imul_nn (1595965313/5000000000) (3254102293/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6184691291/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2518292257/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11028024481/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5582045239/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp191 rp192 h1 h2
  have hx7 : (2410263/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2419945/1048576) := imul_nn (2410263/1048576) (2419945/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4717/2048) (4841/1048576) (by norm_num) hx7
  have hc7 : (-840135629/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6652357883/10000000000) := cos_encl2 _ (4717/2048) (isub (-840135629/1250000000) (-6652357883/10000000000) (imul_py (-6686757089/10000000000) (-3343342913/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-34327943/10000000000) (34327943/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3702295703/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7466412653/10000000000) := sin_encl2 _ (4717/2048) (iadd (3702295703/5000000000) (7466412653/10000000000) (imul_nn (929432801/1250000000) (7435541651/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15435501/5000000000) (15435501/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-4598423/19531250) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-573789309/2500000000) := imul_px (-4598423/19531250) (-573789309/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (510937681/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (653870113/2500000000) := imul_nn (510937681/2000000000) (653870113/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (5007495003/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10296304049/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24610737367/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (779489419/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp193 rp194 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2586325/1048576) := imul_nn (2575659/1048576) (2586325/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5041/2048) (5333/1048576) (by norm_num) hx8
  have hc8 : (-3903332233/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-309703623/400000000) := cos_encl2 _ (5041/2048) (isub (-3903332233/5000000000) (-309703623/400000000) (imul_py (-3887338899/5000000000) (-7774577243/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-7996667/2500000000) (7996667/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6249604779/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1582192323/2500000000) := sin_encl2 _ (5041/2048) (iadd (6249604779/10000000000) (1582192323/2500000000) (imul_nn (1572286591/2500000000) (6289227707/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7908317/2000000000) (7908317/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2544742093/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2483183013/10000000000) := imul_px (-2544742093/10000000000) (-2483183013/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2004356587/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2062991907/10000000000) := imul_nn (2004356587/10000000000) (2062991907/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7470247913/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1953280259/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13307546977/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5401330663/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp195 rp196 h1 h2
  have hx9 : (2721475/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2732349/1048576) := imul_nn (2721475/1048576) (2732349/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2663/1024) (5437/1048576) (by norm_num) hx9
  have hc9 : (-8598609943/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8545087983/10000000000) := cos_encl2 _ (2663/1024) (isub (-8598609943/10000000000) (-8545087983/10000000000) (imul_py (-8571906579/10000000000) (-8571791347/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6675841/2500000000) (6675841/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5105476343/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5194438429/10000000000) := sin_encl2 _ (2663/1024) (iadd (5105476343/10000000000) (5194438429/10000000000) (imul_nn (514992277/1000000000) (2574996001/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44446427/10000000000) (44446427/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-657615677/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-513919331/2000000000) := imul_px (-657615677/2500000000) (-513919331/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (1535269731/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (794534039/5000000000) := imul_nn (1535269731/10000000000) (794534039/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (967957041/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5243524381/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5630072737/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (28595721393/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp197 rp198 h1 h2
  have hx10 : (1425787/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1431685/524288) := imul_nn (1425787/524288) (1431685/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5581/2048) (2949/524288) (by norm_num) hx10
  have hc10 : (-458394037/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2280556299/2500000000) := cos_encl2 _ (5581/2048) (isub (-458394037/500000000) (-2280556299/2500000000) (imul_py (-4572562651/5000000000) (-4572490317/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11377719/5000000000) (11377719/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1997036261/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (819402999/2000000000) := sin_encl2 _ (5581/2048) (iadd (1997036261/5000000000) (819402999/2000000000) (imul_nn (4045511759/10000000000) (2022787879/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-51439237/10000000000) (51439237/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2649761019/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-647389359/2500000000) := imul_px (-2649761019/10000000000) (-647389359/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1133811101/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (37004567/312500000) := imul_nn (1133811101/10000000000) (37004567/312500000) hp10 hs10 (by norm_num)
  have hS10 : (1095012093/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (530793389/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14642087393/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (29779867537/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp199 rp200 h1 h2
  have hx11 : (2969595/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2981893/1048576) := imul_nn (2969595/1048576) (2981893/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1453/512) (6149/1048576) (by norm_num) hx11
  have hc11 : (-1194987027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-952465813/1000000000) := cos_encl2 _ (1453/512) (isub (-1194987027/1250000000) (-952465813/1000000000) (imul_py (-954235921/1000000000) (-149096799/156250000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8768503/5000000000) (8768503/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1467269691/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3046506329/10000000000) := sin_encl2 _ (1453/512) (iadd (1467269691/5000000000) (3046506329/10000000000) (imul_nn (598099429/2000000000) (1495274283/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55957763/10000000000) (55957763/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1312343969/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-641619423/2500000000) := imul_px (-1312343969/5000000000) (-641619423/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (395364839/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (836424187/10000000000) := imul_nn (395364839/5000000000) (836424187/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-54332969/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (87489253/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1879681529/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7654072931/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp201 rp202 h1 h2
  have hx12 : (3077457/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3090095/1048576) := imul_nn (3077457/1048576) (3090095/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6023/2048) (6319/1048576) (by norm_num) hx12
  have hc12 : (-9811335349/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2446783257/2500000000) := cos_encl2 _ (6023/2048) (isub (-9811335349/10000000000) (-2446783257/2500000000) (imul_py (-9799323157/10000000000) (-489957261/500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-375381/312500000) (375381/312500000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (241776959/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (513089641/2500000000) := sin_encl2 _ (6023/2048) (iadd (241776959/1250000000) (513089641/2500000000) (imul_nn (99663451/500000000) (15572697/78125000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-14763337/2500000000) (14763337/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1285145283/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2514652361/10000000000) := imul_px (-1285145283/5000000000) (-2514652361/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (248483391/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (840093/15625000) := imul_nn (248483391/5000000000) (840093/15625000) hp12 hs12 (by norm_num)
  have hS12 : (-1502477159/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-606790777/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (15285935623/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7788487811/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp203 rp204 h1 h2
  have hx13 : (24817/8192) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (24919/8192) := imul_nn (24817/8192) (24919/8192) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6217/2048) (51/8192) (by norm_num) hx13
  have hc13 : (-9950511017/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1987430239/2000000000) := cos_encl2 _ (6217/2048) (isub (-9950511017/10000000000) (-1987430239/2000000000) (imul_py (-4971963729/5000000000) (-4971867377/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-6583559/10000000000) (6583559/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (124446619/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1119406997/10000000000) := sin_encl2 _ (6217/2048) (iadd (124446619/1250000000) (1119406997/10000000000) (imul_nn (1057479727/10000000000) (528750111/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2476271/400000000) (2476271/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-624166637/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2443846121/10000000000) := imul_px (-624166637/2500000000) (-2443846121/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (244841509/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (280868591/10000000000) := imul_nn (244841509/10000000000) (280868591/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2750810433/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4871009229/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6163342551/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (6286963967/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp205 rp206 h1 h2
  have hx14 : (3268739/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3281789/1048576) := imul_nn (3268739/1048576) (3281789/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6397/2048) (6525/1048576) (by norm_num) hx14
  have hc14 : (-9999493287/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-999705249/1000000000) := cos_encl2 _ (6397/2048) (isub (-9999493287/10000000000) (-999705249/1000000000) (imul_py (-9998369679/10000000000) (-4999088049/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-140451/1250000000) (140451/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (118344559/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (121391133/5000000000) := sin_encl2 _ (6397/2048) (iadd (118344559/10000000000) (121391133/5000000000) (imul_nn (705319/39062500) (180565161/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-12443421/2000000000) (12443421/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-150668921/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-472185749/2000000000) := imul_px (-150668921/625000000) (-472185749/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (54587/19531250) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (29265277/5000000000) := imul_nn (54587/19531250) (29265277/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3956161801/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3615968987/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (30844661299/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (31493350389/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp207 rp208 h1 h2
  have hx15 : (104811/32768) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (105237/32768) := imul_nn (104811/32768) (105237/32768) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1641/512) (213/32768) (by norm_num) hx15
  have hc15 : (-9983978683/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9975519961/10000000000) := cos_encl2 _ (1641/512) (isub (-9983978683/10000000000) (-9975519961/10000000000) (imul_py (-9979854743/10000000000) (-9979643901/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-206197/500000000) (206197/500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-136582/1953125) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-569543449/10000000000) := sin_encl2 _ (1641/512) (iadd (-136582/1953125) (-569543449/10000000000) (imul_py (-634428347/10000000000) (-317207471/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64871493/10000000000) (64871493/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-9276353/40000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2268612853/10000000000) := imul_px (-9276353/40000000) (-2268612853/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-32486809/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-25904887/2000000000) := imul_px (-32486809/2000000000) (-25904887/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2557852963/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9500550827/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (15341113627/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (15681912977/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp209 rp210 h1 h2
  have hx16 : (858553/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (862023/262144) := imul_nn (858553/262144) (862023/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6721/2048) (1735/262144) (by norm_num) hx16
  have hc16 : (-9911201849/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4946247281/5000000000) := cos_encl2 _ (6721/2048) (isub (-9911201849/10000000000) (-4946247281/5000000000) (imul_py (-2475489161/2500000000) (-9901739767/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1849041/2000000000) (1849041/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1462409259/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1331306467/10000000000) := sin_encl2 _ (6721/2048) (iadd (-1462409259/10000000000) (-1331306467/10000000000) (imul_py (-1396873161/10000000000) (-279368513/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-32768049/5000000000) (32768049/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-138966677/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1085856379/5000000000) := imul_px (-138966677/625000000) (-1085856379/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-65615019/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-58452703/2000000000) := imul_px (-65615019/2000000000) (-58452703/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (-3113719671/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2334452717/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (30354152159/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (31071562439/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp211 rp212 h1 h2
  have hx17 : (438663/131072) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (440441/131072) := imul_nn (438663/131072) (440441/131072) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1717/512) (889/131072) (by norm_num) hx17
  have hc17 : (-9790548837/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-488089559/500000000) := cos_encl2 _ (1717/512) (isub (-9790548837/10000000000) (-488089559/500000000) (imul_py (-9776282443/10000000000) (-4888028787/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-7133197/5000000000) (7133197/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1084855167/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2037046059/10000000000) := sin_encl2 _ (1717/512) (iadd (-1084855167/5000000000) (-2037046059/10000000000) (imul_py (-525850597/2500000000) (-420670801/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33153973/5000000000) (33153973/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2125780489/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-32392729/156250000) := imul_px (-2125780489/10000000000) (-32392729/156250000) hp17 hc17 (by norm_num)
  have hi17 : (-94220007/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-108153071/2500000000) := imul_px (-94220007/2000000000) (-108153071/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-14580659173/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-13745398241/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (7470763031/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (6127790031/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp213 rp214 h1 h2
  have hx18 : (1789917/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1797155/524288) := imul_nn (1789917/524288) (1797155/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3503/1024) (3619/524288) (by norm_num) hx18
  have hc18 : (-4815750251/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9593211639/10000000000) := cos_encl2 _ (3503/1024) (isub (-4815750251/5000000000) (-9593211639/10000000000) (imul_py (-9612470573/10000000000) (-300382549/312500000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-19029929/10000000000) (19029929/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2823235969/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2690466389/10000000000) := sin_encl2 _ (3503/1024) (iadd (-2823235969/10000000000) (-2690466389/10000000000) (imul_py (-2756884019/10000000000) (-2756818339/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-1327039/200000000) (1327039/200000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2027794269/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-197463401/1000000000) := imul_px (-2027794269/10000000000) (-197463401/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (-594397697/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-276898219/5000000000) := imul_px (-594397697/10000000000) (-276898219/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-8304226721/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-15720032251/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (29288654427/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (30085153717/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp215 rp216 h1 h2
  have hx19 : (3646743/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3661545/1048576) := imul_nn (3646743/1048576) (3661545/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7137/2048) (7401/1048576) (by norm_num) hx19
  have hc19 : (-4720172317/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-293518721/312500000) := cos_encl2 _ (7137/2048) (isub (-4720172317/5000000000) (-293518721/312500000) (imul_py (-9416589131/10000000000) (-376654183/400000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-23755503/10000000000) (23755503/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-429018833/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-65982791/200000000) := sin_encl2 _ (7137/2048) (iadd (-429018833/1250000000) (-65982791/200000000) (imul_py (-134627481/400000000) (-3365603189/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-66463639/10000000000) (66463639/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-965228347/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-938506023/5000000000) := imul_px (-965228347/5000000000) (-938506023/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-140368143/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-164824577/2500000000) := imul_px (-140368143/2000000000) (-164824577/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-2317363767/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-17597044297/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1786675857/625000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (29425855409/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp217 rp218 h1 h2
  have hx20 : (3710605/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3725683/1048576) := imul_nn (3710605/1048576) (3725683/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3631/1024) (7539/1048576) (by norm_num) hx20
  have hc20 : (-1844408037/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9165236387/10000000000) := cos_encl2 _ (3631/1024) (isub (-1844408037/2000000000) (-9165236387/10000000000) (imul_py (-9193757099/10000000000) (-9193519473/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-14141543/5000000000) (14141543/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3999906921/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3867603601/10000000000) := sin_encl2 _ (3631/1024) (iadd (-3999906921/10000000000) (-3867603601/10000000000) (imul_py (-3933806099/10000000000) (-3933704423/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-33050411/5000000000) (33050411/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1834386777/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-356182493/2000000000) := imul_px (-1834386777/10000000000) (-356182493/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-795634829/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-751520547/10000000000) := imul_px (-795634829/10000000000) (-751520547/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-20373296913/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-9688978381/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (27791178883/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (14337167431/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp219 rp220 h1 h2
  have hx21 : (1885519/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1893041/524288) := imul_nn (1885519/524288) (1893041/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1845/512) (3761/524288) (by norm_num) hx21
  have hc21 : (-4491970877/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-35679083/40000000) := cos_encl2 _ (1845/512) (isub (-4491970877/5000000000) (-35679083/40000000) (imul_py (-8951971419/10000000000) (-1790348217/2000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-6394067/2000000000) (6394067/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-904184199/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4392371703/10000000000) := sin_encl2 _ (1845/512) (iadd (-904184199/2000000000) (-4392371703/10000000000) (imul_py (-891340737/2000000000) (-4456589013/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-6421731/1000000000) (6421731/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1740637859/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1687581141/10000000000) := imul_px (-1740637859/10000000000) (-1687581141/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-218982003/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-415508641/5000000000) := imul_px (-218982003/2500000000) (-415508641/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-5528483693/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-21065537903/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (26915250871/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1392165879/500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp221 rp222 h1 h2
  have hx22 : (3828659/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3844173/1048576) := imul_nn (3828659/1048576) (3844173/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7493/2048) (7757/1048576) (by norm_num) hx22
  have hc22 : (-8729142029/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-865576207/1000000000) := cos_encl2 _ (7493/2048) (isub (-8729142029/10000000000) (-865576207/1000000000) (imul_py (-271642843/312500000) (-8692333123/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-36571053/10000000000) (36571053/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1001581507/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2439581519/5000000000) := sin_encl2 _ (7493/2048) (iadd (-1001581507/2000000000) (-2439581519/5000000000) (imul_py (-2471801461/5000000000) (-4943467651/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-64304613/10000000000) (64304613/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-824692727/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1596495213/10000000000) := imul_px (-824692727/5000000000) (-1596495213/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-4731261/50000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-14061371/156250000) := imul_px (-4731261/50000000) (-14061371/156250000) hp22 hs22 (by norm_num)
  have hS22 : (-11881660113/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-5665508279/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (25968998671/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (6735847459/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp223 rp224 h1 h2
  have hx23 : (3883269/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3899131/1048576) := imul_nn (3883269/1048576) (3899131/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (475/128) (7931/1048576) (by norm_num) hx23
  have hc23 : (-4231658599/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-838152861/1000000000) := cos_encl2 _ (475/128) (isub (-4231658599/5000000000) (-838152861/1000000000) (imul_py (-2105635841/2500000000) (-2105575611/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-20386917/5000000000) (20386917/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-272725413/500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-665868089/1250000000) := sin_encl2 _ (475/128) (iadd (-272725413/500000000) (-665868089/1250000000) (imul_py (-2695401793/5000000000) (-2695324693/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-31852337/5000000000) (31852337/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-312258737/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-301757423/2000000000) := imul_px (-312258737/2000000000) (-301757423/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-3930607/39062500) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-119865151/1250000000) := imul_px (-3930607/39062500) (-119865151/1250000000) hp23 hs23 (by norm_num)
  have hS23 : (-25324613911/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-24170820231/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (24962763279/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (6496117157/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (378103/2097152) := rpow_mid 24 (by norm_num) rp225 rp226 h1 h2
  have hx24 : (1968217/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1976231/524288) := imul_nn (1968217/524288) (1976231/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (963/256) (4007/524288) (by norm_num) hx24
  have hc24 : (-8182466723/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8093399273/10000000000) := cos_encl2 _ (963/256) (isub (-8182466723/10000000000) (-8093399273/10000000000) (imul_py (-4069025919/5000000000) (-4068907079/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-8882977/2000000000) (8882977/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2936787447/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5749011041/10000000000) := sin_encl2 _ (963/256) (iadd (-2936787447/5000000000) (-5749011041/10000000000) (imul_py (-5811377831/10000000000) (-726401013/1250000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-62197063/10000000000) (62197063/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-184405757/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-71170103/500000000) := imul_px (-184405757/1250000000) (-71170103/500000000) hp24 hc24 (by norm_num)
  have hi24 : (-66185483/625000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1011089887/10000000000) := imul_px (-66185483/625000000) (-1011089887/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-26799859967/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-25594222291/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (23903795551/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (24973378741/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (721375/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (739747/4194304) := rpow_mid 25 (by norm_num) rp227 rp228 h1 h2
  have hx25 : (3986997/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4003275/1048576) := imul_nn (3986997/1048576) (4003275/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7803/2048) (8139/1048576) (by norm_num) hx25
  have hc25 : (-1579168199/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7799390057/10000000000) := cos_encl2 _ (7803/2048) (isub (-1579168199/2000000000) (-7799390057/10000000000) (imul_py (-7847733729/10000000000) (-7847497323/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-24053633/5000000000) (24053633/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-3129371017/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6136727811/10000000000) := sin_encl2 _ (7803/2048) (iadd (-3129371017/5000000000) (-6136727811/10000000000) (imul_py (-247913131/400000000) (-619764157/1000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-60913759/10000000000) (60913759/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-278516993/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-10731287/80000000) := imul_px (-278516993/2000000000) (-10731287/80000000) hp25 hc25 (by norm_num)
  have hi25 : (-1103850757/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-527725461/5000000000) := imul_px (-1103850757/10000000000) (-527725461/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-7048111233/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-13467816583/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (11399972397/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (23917927819/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (706067/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2897085/16777216) := rpow_mid 26 (by norm_num) rp229 rp230 h1 h2
  have hx26 : (4035577/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4051975/1048576) := imul_nn (4035577/1048576) (4051975/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3949/1024) (8199/1048576) (by norm_num) hx26
  have hc26 : (-3801576751/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1500082457/2000000000) := cos_encl2 _ (3949/1024) (isub (-3801576751/5000000000) (-1500082457/2000000000) (imul_py (-1887974581/2500000000) (-7551667463/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-25627589/5000000000) (25627589/5000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1322822231/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-259832461/400000000) := sin_encl2 _ (3949/1024) (iadd (-1322822231/2000000000) (-259832461/400000000) (imul_py (-3277530767/5000000000) (-3277430573/5000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-59049621/10000000000) (59049621/10000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-328227609/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-252523117/2000000000) := imul_px (-328227609/2500000000) (-252523117/2000000000) hp26 hc26 (by norm_num)
  have hi26 : (-571061439/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-218700321/2000000000) := imul_px (-571061439/5000000000) (-218700321/2000000000) hp26 hs26 (by norm_num)
  have hS26 : (-3688169421/1250000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-28198248751/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (5414455479/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (11412213107/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_nx (2555466293/2000000000) (680006237/500000000) hM hS26 (by norm_num)
  have e2 := imul_nn (12791651069/5000000000) (6767085741/2500000000) hT hI26 (by norm_num)
  have e3 := icmul (-4266958917/1250000000) (-3282800521/1000000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (4224962267/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (3920231247/5000000000) := iadd (4224962267/10000000000) (3920231247/5000000000) (iadd (38360633603/10000000000) (5083558463/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-17495753691/5000000000) (-33309181337/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-10520633959/10000000000) (-1962740111/2000000000) hM hI26 (by norm_num)
  have f3 := icmul (-7423798707/2500000000) (-2843104173/1000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (3253234903/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (138132949/200000000) := isub (3253234903/10000000000) (138132949/200000000) (isub (-25177806827/10000000000) (-11394273689/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4224962267/10000000000)^2 ≤ PRe 26 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3253234903/10000000000)^2 ≤ PIm 26 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 26 σ t (69/128) (35/64) (759/640) (2897085/16777216) (4224962267/10000000000) (3253234903/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (759/640) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  refine ⟨29, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (759/640) ≤ t ∧ t ≤ (381/320) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp181 rp182 h1 h2
  have hx2 : (107745/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (108191/131072) := imul_nn (107745/131072) (108191/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1687/2048) (223/131072) (by norm_num) hx2
  have hc2 : (1356479413/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6807372099/10000000000) := cos_encl2 _ (1687/2048) (isub (1356479413/2000000000) (6807372099/10000000000) (imul_nn (424679979/625000000) (13589779/20000000) pt129.1 hd2.1 (by norm_num)) (imul_px (-12482599/10000000000) (12482599/10000000000) pt129.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7325286273/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7348417933/10000000000) := sin_encl2 _ (1687/2048) (iadd (7325286273/10000000000) (7348417933/10000000000) (imul_nn (7336846793/10000000000) (7336857413/10000000000) pt129.2 hd2.1 (by norm_num)) (imul_px (-289013/250000000) (289013/250000000) pt129.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (185702317/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4684956807/10000000000) := imul_nn (185702317/400000000) (4684956807/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5014166159/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (316082147/625000000) := imul_nn (5014166159/10000000000) (316082147/625000000) hp2 hs2 (by norm_num)
  have hS2 : (585702317/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14684956807/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5014166159/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (316082147/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp183 rp184 h1 h2
  have hx3 : (683087/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (686001/524288) := imul_nn (683087/524288) (686001/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1337/1024) (1457/524288) (by norm_num) hx3
  have hc3 : (2593539987/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2647188157/10000000000) := cos_encl2 _ (1337/1024) (isub (2593539987/10000000000) (2647188157/10000000000) (imul_nn (655089753/2500000000) (655092283/2500000000) pt130.1 hd3.1 (by norm_num)) (imul_px (-1072761/400000000) (1072761/400000000) pt130.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (482162961/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9657860537/10000000000) := sin_encl2 _ (1337/1024) (iadd (482162961/500000000) (9657860537/10000000000) (imul_nn (1930108249/2000000000) (603161157/625000000) pt130.2 hd3.1 (by norm_num)) (imul_px (-291281/400000000) (291281/400000000) pt130.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (88888827/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (292830781/2000000000) := imul_nn (88888827/625000000) (292830781/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (165252513/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5341741267/10000000000) := imul_nn (165252513/312500000) (5341741267/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16064779157/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2018638839/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (412089863/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10399055619/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp185 rp186 h1 h2
  have hx4 : (107745/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (108191/65536) := imul_nn (107745/65536) (108191/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1687/1024) (223/65536) (by norm_num) hx4
  have hc4 : (-199955623/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-731963751/10000000000) := cos_encl2 _ (1687/1024) (isub (-199955623/2500000000) (-731963751/10000000000) (imul_py (-765895339/10000000000) (-95736363/1250000000) pt131.1 hd4.1 (by norm_num)) (imul_px (-33927153/10000000000) (33927153/10000000000) pt131.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1993592647/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9973233199/10000000000) := sin_encl2 _ (1687/1024) (iadd (1993592647/2000000000) (9973233199/10000000000) (imul_nn (1994113871/2000000000) (9970627079/10000000000) pt131.2 hd4.1 (by norm_num)) (imul_nx (-65153/250000000) (65153/250000000) pt131.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-75766247/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-34295557/1000000000) := imul_px (-75766247/2000000000) (-34295557/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (1167601713/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1180940859/2500000000) := imul_nn (1167601713/2500000000) (1180940859/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (7842973961/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7903077571/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14972653427/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3024563811/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp187 rp188 h1 h2
  have hx5 : (2001409/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2009599/1048576) := imul_nn (2001409/1048576) (2009599/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3917/2048) (4095/1048576) (by norm_num) hx5
  have hc5 : (-423580183/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1657514107/5000000000) := cos_encl2 _ (3917/2048) (isub (-423580183/1250000000) (-1657514107/5000000000) (imul_py (-167592381/500000000) (-1675911029/5000000000) pt132.1 hd5.1 (by norm_num)) (imul_px (-9198461/2500000000) (9198461/2500000000) pt132.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9408362357/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4717307061/5000000000) := sin_encl2 _ (3917/2048) (iadd (9408362357/10000000000) (4717307061/5000000000) (imul_nn (2355363079/2500000000) (9421524163/10000000000) pt132.2 hd5.1 (by norm_num)) (imul_nx (-13089959/10000000000) (13089959/10000000000) pt132.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1423106063/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-274958933/2000000000) := imul_px (-1423106063/10000000000) (-274958933/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (3901796771/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (792438899/2000000000) := imul_nn (3901796771/10000000000) (792438899/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (14262841859/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14431360477/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9437225099/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (381700271/200000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp189 rp190 h1 h2
  have hx6 : (1113849/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1118471/524288) := imul_nn (1113849/524288) (1118471/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (545/256) (2311/524288) (by norm_num) hx6
  have hc6 : (-5333228929/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-131459927/250000000) := cos_encl2 _ (545/256) (isub (-5333228929/10000000000) (-131459927/250000000) (imul_py (-5295838729/10000000000) (-66197341/125000000) pt133.1 hd6.1 (by norm_num)) (imul_px (-186951/50000000) (186951/50000000) pt133.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1691829991/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4252959617/5000000000) := sin_encl2 _ (545/256) (iadd (1691829991/2000000000) (4252959617/5000000000) (imul_nn (8482493391/10000000000) (4241287899/5000000000) pt133.2 hd6.1 (by norm_num)) (imul_nx (-5835859/2500000000) (5835859/2500000000) pt133.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2030103679/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-986896779/5000000000) := imul_px (-2030103679/10000000000) (-986896779/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (63504583/200000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (809448561/2500000000) := imul_nn (63504583/200000000) (809448561/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (611636909/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12457566919/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5512419837/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11161403897/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp191 rp192 h1 h2
  have hx7 : (604957/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (607459/262144) := imul_nn (604957/262144) (607459/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (37/16) (1251/262144) (by norm_num) hx7
  have hc7 : (-6790636639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1680046817/2500000000) := cos_encl2 _ (37/16) (isub (-6790636639/10000000000) (-1680046817/2500000000) (imul_py (-422215651/625000000) (-6755373491/10000000000) pt134.1 hd7.1 (by norm_num)) (imul_px (-35186223/10000000000) (35186223/10000000000) pt134.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7340864987/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3702712741/5000000000) := sin_encl2 _ (37/16) (iadd (7340864987/10000000000) (3702712741/5000000000) (imul_nn (1474620651/2000000000) (3686593607/5000000000) pt134.2 hd7.1 (by norm_num)) (imul_nx (-8059567/2500000000) (8059567/2500000000) pt134.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-594689117/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-231855933/1000000000) := imul_px (-594689117/2500000000) (-231855933/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (633175473/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1297058339/5000000000) := imul_nn (633175473/2500000000) (1297058339/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (615873857/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10139007589/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (614559531/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3114615559/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp193 rp194 h1 h2
  have hx8 : (323235/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (324573/131072) := imul_nn (323235/131072) (324573/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5061/2048) (669/131072) (by norm_num) hx8
  have hc8 : (-3933717959/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1950977673/2500000000) := cos_encl2 _ (5061/2048) (isub (-3933717959/5000000000) (-1950977673/2500000000) (imul_py (-7835724339/10000000000) (-7835622271/10000000000) pt135.1 hd8.1 (by norm_num)) (imul_px (-31711579/10000000000) (31711579/10000000000) pt135.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3086464729/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (78162481/125000000) := sin_encl2 _ (5061/2048) (iadd (3086464729/5000000000) (78162481/125000000) (imul_nn (388307719/625000000) (3106502217/5000000000) pt135.2 hd8.1 (by norm_num)) (imul_nx (-19997023/5000000000) (19997023/5000000000) pt135.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-160284487/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2502849437/10000000000) := imul_px (-160284487/625000000) (-2502849437/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1979765483/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (101914643/500000000) := imul_nn (1979765483/10000000000) (101914643/500000000) hp8 hs8 (by norm_num)
  have hS8 : (45558937/62500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (954519769/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26562146723/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6738804333/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp195 rp196 h1 h2
  have hx9 : (2732179/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2743149/1048576) := imul_nn (2732179/1048576) (2743149/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5347/2048) (5485/1048576) (by norm_num) hx9
  have hc9 : (-8650740487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8597666633/10000000000) := cos_encl2 _ (5347/2048) (isub (-8650740487/10000000000) (-8597666633/10000000000) (imul_py (-2156065639/2500000000) (-2156036141/2500000000) pt136.1 hd9.1 (by norm_num)) (imul_px (-26477931/10000000000) (26477931/10000000000) pt136.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (627080667/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5106939963/10000000000) := sin_encl2 _ (5347/2048) (iadd (627080667/1250000000) (5106939963/10000000000) (imul_nn (5061758023/10000000000) (1265456819/2500000000) pt136.2 hd9.1 (by norm_num)) (imul_nx (-45112687/10000000000) (45112687/10000000000) pt136.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1323205169/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-6463519/25000000) := imul_px (-1323205169/5000000000) (-6463519/25000000) hp9 hc9 (by norm_num)
  have hi9 : (60342293/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (195287599/1250000000) := imul_nn (60342293/400000000) (195287599/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (2321509791/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (631343819/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1754419003/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7129379531/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp197 rp198 h1 h2
  have hx10 : (2863369/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2875127/1048576) := imul_nn (2863369/1048576) (2875127/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1401/512) (5879/1048576) (by norm_num) hx10
  have hc10 : (-9212086247/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4583866013/5000000000) := cos_encl2 _ (1401/512) (isub (-9212086247/10000000000) (-4583866013/5000000000) (imul_py (-4594990679/5000000000) (-1837967383/2000000000) pt137.1 hd10.1 (by norm_num)) (imul_px (-22104889/10000000000) (22104889/10000000000) pt137.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (778206353/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (124816993/312500000) := sin_encl2 _ (1401/512) (iadd (778206353/2000000000) (124816993/312500000) (imul_nn (1971278393/5000000000) (788523751/2000000000) pt137.2 hd10.1 (by norm_num)) (imul_nx (-51525021/10000000000) (51525021/10000000000) pt137.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-166408599/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-81327363/312500000) := imul_px (-166408599/625000000) (-81327363/312500000) hp10 hc10 (by norm_num)
  have hi10 : (1104560567/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (115441363/1000000000) := imul_nn (1104560567/10000000000) (115441363/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (990240999/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (306034367/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (5835052923/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (14835965877/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp199 rp200 h1 h2
  have hx11 : (745473/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (748543/262144) := imul_nn (745473/262144) (748543/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1459/512) (1535/262144) (by norm_num) hx11
  have hc11 : (-9593604039/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4779864573/5000000000) := cos_encl2 _ (1459/512) (isub (-9593604039/10000000000) (-4779864573/5000000000) (imul_py (-2394187171/2500000000) (-9576584501/10000000000) pt138.1 hd11.1 (by norm_num)) (imul_px (-3371071/2000000000) (3371071/2000000000) pt138.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2822394681/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2934598491/10000000000) := sin_encl2 _ (1459/512) (iadd (2822394681/10000000000) (2934598491/10000000000) (imul_nn (2878471911/10000000000) (2878521261/10000000000) pt138.2 hd11.1 (by norm_num)) (imul_nx (-5607723/1000000000) (5607723/1000000000) pt138.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1316971243/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2575927793/10000000000) := imul_px (-1316971243/5000000000) (-2575927793/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (760511599/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (402849837/5000000000) := imul_nn (760511599/10000000000) (402849837/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-81682561/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-127652857/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (14967888107/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7619407857/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp201 rp202 h1 h2
  have hx12 : (3089819/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3102309/1048576) := imul_nn (3089819/1048576) (3102309/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6047/2048) (6245/1048576) (by norm_num) hx12
  have hc12 : (-9833195603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9810647819/10000000000) := cos_encl2 _ (6047/2048) (isub (-9833195603/10000000000) (-9810647819/10000000000) (imul_py (-9822008809/10000000000) (-9821834613/10000000000) pt139.1 hd12.1 (by norm_num)) (imul_px (-5593397/5000000000) (5593397/5000000000) pt139.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (363960989/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1936832059/10000000000) := sin_encl2 _ (6047/2048) (iadd (363960989/2000000000) (1936832059/10000000000) (imul_nn (375660369/2000000000) (1878335159/10000000000) pt139.2 hd12.1 (by norm_num)) (imul_nx (-584969/100000000) (584969/100000000) pt139.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-257601733/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2520694123/10000000000) := imul_px (-257601733/1000000000) (-2520694123/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (116892679/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (101478973/2000000000) := imul_nn (116892679/2500000000) (101478973/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1614738909/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-132417349/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3040334693/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (30985026293/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp203 rp204 h1 h2
  have hx13 : (3189569/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3202239/1048576) := imul_nn (3189569/1048576) (3202239/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3121/1024) (6335/1048576) (by norm_num) hx13
  have hc13 : (-2490437577/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4975129201/5000000000) := cos_encl2 _ (3121/1024) (isub (-2490437577/2500000000) (-4975129201/5000000000) (imul_py (-1991219041/2000000000) (-1991182701/2000000000) pt140.1 hd13.1 (by norm_num)) (imul_px (-5655103/10000000000) (5655103/10000000000) pt140.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (175174303/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (996188631/10000000000) := sin_encl2 _ (3121/1024) (iadd (175174303/2000000000) (996188631/10000000000) (imul_nn (936021531/10000000000) (187207723/2000000000) pt140.2 hd13.1 (by norm_num)) (imul_nx (-234961/39062500) (234961/39062500) pt140.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-124974329/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-122353479/500000000) := imul_px (-124974329/500000000) (-122353479/500000000) hp13 hc13 (by norm_num)
  have hi13 : (26925413/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (249952071/10000000000) := imul_nn (26925413/1250000000) (249952071/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2864482199/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-63692707/125000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (15309375117/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7808744591/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp205 rp206 h1 h2
  have hx14 : (410171/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (411845/131072) := imul_nn (410171/131072) (411845/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3211/1024) (837/131072) (by norm_num) hx14
  have hc14 : (-10000202459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9999251373/10000000000) := cos_encl2 _ (3211/1024) (isub (-10000202459/10000000000) (-9999251373/10000000000) (imul_py (-9999828861/10000000000) (-9999624971/10000000000) pt141.1 hd14.1 (by norm_num)) (imul_px (-186799/5000000000) (186799/5000000000) pt141.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-2676903/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (30590317/2500000000) := sin_encl2 _ (3211/1024) (iadd (-2676903/5000000000) (30590317/2500000000) (imul_nn (29251567/5000000000) (7313041/1250000000) pt141.2 hd14.1 (by norm_num)) (imul_nx (-3192847/500000000) (3192847/500000000) pt141.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-482174741/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2361448039/10000000000) := imul_px (-482174741/2000000000) (-2361448039/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1290709/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (737479/250000000) := imul_px (-1290709/10000000000) (737479/250000000) hp14 hs14 (by norm_num)
  have hS14 : (-8139838103/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7456864599/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1224698381/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (7816119381/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp207 rp208 h1 h2
  have hx15 : (3367265/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3380895/1048576) := imul_nn (3367265/1048576) (3380895/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3295/1024) (6815/1048576) (by norm_num) hx15
  have hc15 : (-1995188579/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-311432483/312500000) := cos_encl2 _ (3295/1024) (isub (-1995188579/2000000000) (-311432483/312500000) (imul_py (-1246374559/1250000000) (-9970785879/10000000000) pt142.1 hd15.1 (by norm_num)) (imul_nx (-4946423/10000000000) (4946423/10000000000) pt142.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-206468899/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-348125357/5000000000) := sin_encl2 _ (3295/1024) (iadd (-206468899/2500000000) (-348125357/5000000000) (imul_py (-761071193/10000000000) (-761055117/10000000000) pt142.2 hd15.1 (by norm_num)) (imul_nx (-64804403/10000000000) (64804403/10000000000) pt142.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2317221689/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2266411331/10000000000) := imul_px (-2317221689/10000000000) (-2266411331/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-38367037/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-39584987/2500000000) := imul_px (-38367037/2000000000) (-39584987/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-653566237/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-972327593/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1521281217/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (3888267197/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp209 rp210 h1 h2
  have hx16 : (3447459/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3461469/1048576) := imul_nn (3447459/1048576) (3461469/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6747/2048) (7005/1048576) (by norm_num) hx16
  have hc16 : (-9893596251/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2468258519/2500000000) := cos_encl2 _ (6747/2048) (isub (-9893596251/10000000000) (-2468258519/2500000000) (imul_py (-2470856359/2500000000) (-9883204891/10000000000) pt143.1 hd16.1 (by norm_num)) (imul_nx (-2034163/2000000000) (2034163/2000000000) pt143.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1588491763/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-728202783/5000000000) := sin_encl2 _ (6747/2048) (iadd (-1588491763/10000000000) (-728202783/5000000000) (imul_py (-380616413/2500000000) (-1522431677/10000000000) pt143.2 hd16.1 (by norm_num)) (imul_nx (-66026111/10000000000) (66026111/10000000000) pt143.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2219517213/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2167440571/10000000000) := imul_px (-2219517213/10000000000) (-2167440571/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-356360289/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-31972669/1000000000) := imul_px (-356360289/10000000000) (-31972669/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (-2535315401/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-11890716501/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (30069264051/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (15393205443/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp211 rp212 h1 h2
  have hx17 : (3523229/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3537251/1048576) := imul_nn (3523229/1048576) (3537251/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6895/2048) (7011/1048576) (by norm_num) hx17
  have hc17 : (-9762627569/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4866280533/5000000000) := cos_encl2 _ (6895/2048) (isub (-9762627569/10000000000) (-4866280533/5000000000) (imul_py (-4873851631/5000000000) (-9747485373/10000000000) pt144.1 hd17.1 (by norm_num)) (imul_nx (-14924307/10000000000) (14924307/10000000000) pt144.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1148638799/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2166877307/10000000000) := sin_encl2 _ (6895/2048) (iadd (-1148638799/5000000000) (-2166877307/10000000000) (imul_py (-174383/781250) (-446410501/2000000000) pt144.2 hd17.1 (by norm_num)) (imul_nx (-32587599/5000000000) (32587599/5000000000) pt144.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1059859031/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2066926987/10000000000) := imul_px (-1059859031/5000000000) (-2066926987/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-15587443/312500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-460184853/10000000000) := imul_px (-15587443/312500000) (-460184853/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-14796295067/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-436176359/312500000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (236563727/80000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (30326226033/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp213 rp214 h1 h2
  have hx18 : (898575/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (902129/262144) := imul_nn (898575/262144) (902129/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3517/1024) (1777/262144) (by norm_num) hx18
  have hc18 : (-959345883/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4777042207/5000000000) := cos_encl2 _ (3517/1024) (isub (-959345883/1000000000) (-4777042207/5000000000) (imul_py (-1914776321/2000000000) (-9573661639/10000000000) pt145.1 hd18.1 (by norm_num)) (imul_nx (-783089/400000000) (783089/400000000) pt145.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1476470701/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-176442361/625000000) := sin_encl2 _ (3517/1024) (iadd (-1476470701/5000000000) (-176442361/625000000) (imul_py (-2888042767/10000000000) (-2887976411/10000000000) pt145.2 hd18.1 (by norm_num)) (imul_nx (-12979727/2000000000) (12979727/2000000000) pt145.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2019785061/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-393316039/2000000000) := imul_px (-2019785061/10000000000) (-393316039/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (-124341117/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-290546357/5000000000) := imul_px (-124341117/2000000000) (-290546357/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-65687813/39062500) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-15924223683/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2894876029/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (29745133319/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp215 rp216 h1 h2
  have hx19 : (457693/131072) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (459555/131072) := imul_nn (457693/131072) (459555/131072) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3583/1024) (931/131072) (by norm_num) hx19
  have hc19 : (-9392839071/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-467145033/500000000) := cos_encl2 _ (3583/1024) (isub (-9392839071/10000000000) (-467145033/500000000) (imul_py (-374719521/400000000) (-4683875853/5000000000) pt146.1 hd19.1 (by norm_num)) (imul_nx (-12425523/5000000000) (12425523/5000000000) pt146.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-142609041/400000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3432056757/10000000000) := sin_encl2 _ (3583/1024) (iadd (-142609041/400000000) (-3432056757/10000000000) (imul_py (-3498685521/10000000000) (-3498597261/10000000000) pt146.2 hd19.1 (by norm_num)) (imul_nx (-8317563/1250000000) (8317563/1250000000) pt146.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-960371139/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-933540171/5000000000) := imul_px (-960371139/5000000000) (-933540171/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-91131663/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-171465103/2500000000) := imul_px (-91131663/1250000000) (-171465103/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-9368411203/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-711652161/400000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (14109853493/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (29059272907/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp217 rp218 h1 h2
  have hx20 : (3724905/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3740055/1048576) := imul_nn (3724905/1048576) (3740055/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3645/1024) (7575/1048576) (by norm_num) hx20
  have hc20 : (-573027533/625000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9109555063/10000000000) := cos_encl2 _ (3645/1024) (isub (-573027533/625000000) (-9109555063/10000000000) (imul_py (-9139117033/10000000000) (-4569439279/5000000000) pt147.1 hd20.1 (by norm_num)) (imul_nx (-5864699/2000000000) (5864699/2000000000) pt147.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1031288043/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3993002773/10000000000) := sin_encl2 _ (3645/1024) (iadd (-1031288043/2500000000) (-3993002773/10000000000) (imul_py (-63423913/156250000) (-4059024513/10000000000) pt147.2 hd20.1 (by norm_num)) (imul_nx (-3301087/500000000) (3301087/500000000) pt147.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-182372509/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1770092933/10000000000) := imul_px (-182372509/1000000000) (-1770092933/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-41027389/500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-77588707/1000000000) := imul_px (-41027389/500000000) (-77588707/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2570068437/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-9780698479/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (13699579603/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (28283385837/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp219 rp220 h1 h2
  have hx21 : (3785849/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3800967/1048576) := imul_nn (3785849/1048576) (3800967/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7409/2048) (7559/1048576) (by norm_num) hx21
  have hc21 : (-1115125823/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8854699357/10000000000) := cos_encl2 _ (7409/2048) (isub (-1115125823/1250000000) (-8854699357/10000000000) (imul_py (-4443984221/5000000000) (-8887737499/10000000000) pt148.1 hd21.1 (by norm_num)) (imul_nx (-16519071/5000000000) (16519071/5000000000) pt148.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-929417153/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1129705769/2500000000) := sin_encl2 _ (7409/2048) (iadd (-929417153/2000000000) (-1129705769/2500000000) (imul_py (-4583013963/10000000000) (-2291447439/5000000000) pt148.2 hd21.1 (by norm_num)) (imul_nx (-32035901/5000000000) (32035901/5000000000) pt148.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-69137767/400000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1675269921/10000000000) := imul_px (-69137767/400000000) (-1675269921/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-112546553/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-427470661/5000000000) := imul_px (-112546553/1250000000) (-427470661/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-22288991671/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-21236666879/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (13249393391/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (5485688903/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp221 rp222 h1 h2
  have hx22 : (1921741/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1929523/524288) := imul_nn (1921741/524288) (1929523/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3761/1024) (3891/524288) (by norm_num) hx22
  have hc22 : (-8659298373/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4291931761/5000000000) := cos_encl2 _ (3761/1024) (isub (-8659298373/10000000000) (-4291931761/5000000000) (imul_py (-4310849833/5000000000) (-8621462229/10000000000) pt149.1 hd22.1 (by norm_num)) (imul_nx (-37598707/10000000000) (37598707/10000000000) pt149.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-160318039/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5002065949/10000000000) := sin_encl2 _ (3761/1024) (iadd (-160318039/312500000) (-5002065949/10000000000) (imul_py (-5066191359/10000000000) (-2533025919/5000000000) pt149.2 hd22.1 (by norm_num)) (imul_nx (-63985889/10000000000) (63985889/10000000000) pt149.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1636188383/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-63329361/400000000) := imul_px (-1636188383/10000000000) (-63329361/400000000) hp22 hc22 (by norm_num)
  have hi22 : (-969355259/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-230649083/2500000000) := imul_px (-969355259/10000000000) (-230649083/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-11962590027/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-2852487613/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (25529431523/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (26505848183/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp223 rp224 h1 h2
  have hx23 : (1949565/524288) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (1957507/524288) := imul_nn (1949565/524288) (1957507/524288) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7631/2048) (3971/524288) (by norm_num) hx23
  have hc23 : (-4190886911/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1037244003/1250000000) := cos_encl2 _ (7631/2048) (isub (-4190886911/5000000000) (-1037244003/1250000000) (imul_py (-8339982533/10000000000) (-8339743313/10000000000) pt150.1 hd23.1 (by norm_num)) (imul_nx (-41791289/10000000000) (41791289/10000000000) pt150.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1116167707/2000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2727172427/5000000000) := sin_encl2 _ (7631/2048) (iadd (-1116167707/2000000000) (-2727172427/5000000000) (imul_py (-1379417707/2500000000) (-5517512561/10000000000) pt150.2 hd23.1 (by norm_num)) (imul_nx (-63167707/10000000000) (63167707/10000000000) pt150.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1546250747/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1493742213/10000000000) := imul_px (-1546250747/10000000000) (-1493742213/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-1029540517/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-122731867/1250000000) := imul_px (-1029540517/10000000000) (-122731867/1250000000) hp23 hs23 (by norm_num)
  have hS23 : (-25471430801/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-24313643117/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (12249945503/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (25523993247/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (378103/2097152) := rpow_mid 24 (by norm_num) rp225 rp226 h1 h2
  have hx24 : (987985/262144) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (991919/262144) := imul_nn (987985/262144) (991919/262144) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3867/1024) (1967/262144) (by norm_num) hx24
  have hc24 : (-4048274843/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4003665993/5000000000) := cos_encl2 _ (3867/1024) (isub (-4048274843/5000000000) (-4003665993/5000000000) (imul_py (-322082167/400000000) (-8051827497/10000000000) pt151.1 hd24.1 (by norm_num)) (imul_nx (-44495511/10000000000) (44495511/10000000000) pt151.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-5849979/9765625) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2934687113/5000000000) := sin_encl2 _ (3867/1024) (iadd (-5849979/9765625) (-2934687113/5000000000) (imul_py (-592995983/1000000000) (-1482448223/2500000000) pt151.2 hd24.1 (by norm_num)) (imul_nx (-30209333/5000000000) (30209333/5000000000) pt151.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1459755767/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-352066309/2500000000) := imul_px (-1459755767/10000000000) (-352066309/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (-216005333/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1032258397/10000000000) := imul_px (-216005333/2000000000) (-1032258397/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-3366398321/1250000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-25721908353/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (23419864341/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (489834697/200000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (721375/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (739747/4194304) := rpow_mid 25 (by norm_num) rp227 rp228 h1 h2
  have hx25 : (4002351/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4018641/1048576) := imul_nn (4002351/1048576) (4018641/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7833/2048) (8145/1048576) (by norm_num) hx25
  have hc25 : (-7805137003/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3853421023/5000000000) := cos_encl2 _ (7833/2048) (isub (-7805137003/10000000000) (-3853421023/5000000000) (imul_py (-193902663/250000000) (-7755872529/10000000000) pt152.1 hd25.1 (by norm_num)) (imul_nx (-49030483/10000000000) (49030483/10000000000) pt152.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6372363191/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6251678897/10000000000) := sin_encl2 _ (7833/2048) (iadd (-6372363191/10000000000) (-6251678897/10000000000) (imul_py (-3156058129/5000000000) (-631192583/1000000000) pt152.2 hd25.1 (by norm_num)) (imul_nx (-60246933/10000000000) (60246933/10000000000) pt152.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-688293777/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1325493617/10000000000) := imul_px (-688293777/5000000000) (-1325493617/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-140486257/1250000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1075221267/10000000000) := imul_px (-140486257/1250000000) (-1075221267/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-14153887061/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-2704740197/1000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (4459194857/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (23416513583/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (706067/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2897085/16777216) := rpow_mid 26 (by norm_num) rp229 rp230 h1 h2
  have hx26 : (4051591/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4067705/1048576) := imul_nn (4051591/1048576) (4067705/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7929/2048) (8057/1048576) (by norm_num) hx26
  have hc26 : (-60024439/80000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1850088717/2500000000) := cos_encl2 _ (7929/2048) (isub (-60024439/80000000) (-1850088717/2500000000) (imul_py (-7451814861/10000000000) (-3725797441/5000000000) pt153.1 hd26.1 (by norm_num)) (imul_nx (-25620007/5000000000) (25620007/5000000000) pt153.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1681468777/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6611162423/10000000000) := sin_encl2 _ (7929/2048) (iadd (-1681468777/2500000000) (-6611162423/10000000000) (imul_py (-1333723439/2000000000) (-416776271/625000000) pt153.2 hd26.1 (by norm_num)) (imul_nx (-57257913/10000000000) (57257913/10000000000) pt153.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1295625433/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-124577197/1000000000) := imul_px (-1295625433/10000000000) (-124577197/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (-580711123/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-278229929/2500000000) := imul_px (-580711123/5000000000) (-278229929/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (-5920679911/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-1414658697/500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (21134552039/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (22303593867/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2766575/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2838741/16777216) := rpow_mid 27 (by norm_num) rp231 rp232 h1 h2
  have hx27 : (4098523/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4114981/1048576) := imul_nn (4098523/1048576) (4114981/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (8021/2048) (8229/1048576) (by norm_num) hx27
  have hc27 : (-899967317/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7089704029/10000000000) := cos_encl2 _ (8021/2048) (isub (-899967317/1250000000) (-7089704029/10000000000) (imul_py (-1786207823/2500000000) (-7144611273/10000000000) pt154.1 hd27.1 (by norm_num)) (imul_nx (-13726811/2500000000) (13726811/2500000000) pt154.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1763149451/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3470120069/5000000000) := sin_encl2 _ (8021/2048) (iadd (-1763149451/2500000000) (-3470120069/5000000000) (imul_py (-6996526697/10000000000) (-1399262249/2000000000) pt154.2 hd27.1 (by norm_num)) (imul_nx (-56071107/10000000000) (56071107/10000000000) pt154.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-38069101/312500000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1169097299/10000000000) := imul_px (-38069101/312500000) (-1169097299/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-74582169/625000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-286112649/2500000000) := imul_px (-74582169/625000000) (-286112649/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (-30821610787/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-29462271239/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3988247467/2000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (21159143271/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2712095/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2783631/16777216) := rpow_mid 28 (by norm_num) rp233 rp234 h1 h2
  have hx28 : (4143489/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4160127/1048576) := imul_nn (4143489/1048576) (4160127/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8109/2048) (8319/1048576) (by norm_num) hx28
  have hc28 : (-1723897109/2500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3389795189/5000000000) := cos_encl2 _ (8109/2048) (isub (-1723897109/2500000000) (-3389795189/5000000000) (imul_py (-6837697003/10000000000) (-6837481811/10000000000) pt155.1 hd28.1 (by norm_num)) (imul_nx (-57891433/10000000000) (57891433/10000000000) pt155.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3675613237/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3621250747/5000000000) := sin_encl2 _ (8109/2048) (iadd (-3675613237/5000000000) (-3621250747/5000000000) (imul_py (-7296978807/10000000000) (-7296749161/10000000000) pt155.2 hd28.1 (by norm_num)) (imul_nx (-54247667/10000000000) (54247667/10000000000) pt155.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-114409767/1000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-219188847/2000000000) := imul_px (-114409767/1000000000) (-219188847/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (-15246199/125000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-585387709/5000000000) := imul_px (-15246199/125000000) (-585387709/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-31965708457/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-15279107737/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3744308283/2000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (19988367853/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2660545/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1365735/8388608) := rpow_mid 29 (by norm_num) rp235 rp236 h1 h2
  have hx29 : (4187385/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4204295/1048576) := imul_nn (4187385/1048576) (4204295/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8195/2048) (8455/1048576) (by norm_num) hx29
  have hc29 : (-1317288749/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-404001911/625000000) := cos_encl2 _ (8195/2048) (isub (-1317288749/2000000000) (-404001911/625000000) (imul_py (-3262671613/5000000000) (-1305026219/2000000000) pt156.1 hd29.1 (by norm_num)) (imul_nx (-61100519/10000000000) (61100519/10000000000) pt156.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1526041519/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7524729443/10000000000) := sin_encl2 _ (8195/2048) (iadd (-1526041519/2000000000) (-7524729443/10000000000) (imul_py (-947198961/1250000000) (-151546907/200000000) pt156.2 hd29.1 (by norm_num)) (imul_nx (-52615907/10000000000) (52615907/10000000000) pt156.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-134040963/1250000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-256267849/2500000000) := imul_px (-134040963/1250000000) (-256267849/2500000000) hp29 hc29 (by norm_num)
  have hi29 : (-1242261121/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1193277913/10000000000) := imul_px (-1242261121/10000000000) (-1193277913/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-33038036161/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-3158328687/1000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (8739640147/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (939754497/500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (7155588431/5000000000) (15228469793/10000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (20729333973/10000000000) (559447599/250000000) hT hI29 (by norm_num)
  have e3 := icmul (-3887187927/1250000000) (-7431767621/2500000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (3943007419/10000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (7879303269/10000000000) := iadd (3943007419/10000000000) (7879303269/10000000000) (iadd (7008102167/2000000000) (37606373753/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7867182361/2000000000) (-2340987767/625000000) hT hS29 (by norm_num)
  have f2 := imul_py (-866336177/1000000000) (-7920298883/10000000000) hM hI29 (by norm_num)
  have f3 := icmul (-36025572509/10000000000) (-34605059477/10000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (637889311/2000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (7233130007/10000000000) := isub (637889311/2000000000) (7233130007/10000000000) (isub (-15707806461/5000000000) (-14396221251/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3943007419/10000000000)^2 ≤ PRe 29 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (637889311/2000000000)^2 ≤ PIm 29 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 29 σ t (69/128) (35/64) (381/320) (1365735/8388608) (3943007419/10000000000) (637889311/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (381/320) ≤ t) (h4 : t ≤ (153/128)) : ZC σ t := by
  refine ⟨46, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (381/320) ≤ t ∧ t ≤ (153/128) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (864857/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (868775/1048576) := imul_nn (864857/1048576) (868775/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1693/2048) (1959/1048576) (by norm_num) hx2
  have hc2 : (6759609647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6787109873/10000000000) := cos_encl2 _ (1693/2048) (isub (6759609647/10000000000) (6787109873/10000000000) (imul_nn (6773353849/10000000000) (6773365671/10000000000) pt237.1 hd2.1 (by norm_num)) (imul_px (-6872101/5000000000) (6872101/5000000000) pt237.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3672032817/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (921173391/1250000000) := sin_encl2 _ (1693/2048) (iadd (3672032817/5000000000) (921173391/1250000000) (imul_nn (7356719961/10000000000) (7356732801/10000000000) pt237.2 hd2.1 (by norm_num)) (imul_px (-12654327/10000000000) (12654327/10000000000) pt237.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2326041903/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4696375221/10000000000) := imul_nn (2326041903/5000000000) (4696375221/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5054316831/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5099284931/10000000000) := imul_nn (5054316831/10000000000) (5099284931/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7326041903/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14696375221/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5054316831/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5099284931/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1371441/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1376975/1048576) := imul_nn (1371441/1048576) (1376975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (671/512) (2767/1048576) (by norm_num) hx3
  have hc3 : (2547707587/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1299357843/5000000000) := cos_encl2 _ (671/512) (isub (2547707587/10000000000) (1299357843/5000000000) (imul_nn (643301789/2500000000) (2573216117/10000000000) pt238.1 hd3.1 (by norm_num)) (imul_px (-25499569/10000000000) (25499569/10000000000) pt238.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1207054287/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2417512109/2500000000) := sin_encl2 _ (671/512) (iadd (1207054287/1250000000) (2417512109/2500000000) (imul_nn (9663224543/10000000000) (9663258189/10000000000) pt238.2 hd3.1 (by norm_num)) (imul_px (-6790247/10000000000) (6790247/10000000000) pt238.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (704565331/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (181216709/1250000000) := imul_nn (704565331/5000000000) (181216709/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (5340949537/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2697292917/5000000000) := imul_nn (5340949537/10000000000) (2697292917/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4015303617/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16146108893/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (162426037/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2098774153/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (865367/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (868777/524288) := imul_nn (865367/524288) (868777/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3387/2048) (1705/524288) (by norm_num) hx4
  have hc4 : (-215394477/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-398378451/5000000000) := cos_encl2 _ (3387/2048) (isub (-215394477/2500000000) (-398378451/5000000000) (imul_py (-414584799/5000000000) (-207291303/2500000000) pt239.1 hd4.1 (by norm_num)) (imul_px (-3240831/1000000000) (3240831/1000000000) pt239.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4981407709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2492065271/2500000000) := sin_encl2 _ (3387/2048) (iadd (4981407709/5000000000) (2492065271/2500000000) (imul_nn (4982755951/5000000000) (49827823/50000000) pt239.2 hd4.1 (by norm_num)) (imul_nx (-674121/2500000000) (674121/2500000000) pt239.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-206262521/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-188689499/5000000000) := imul_px (-206262521/5000000000) (-188689499/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (943765229/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (238641061/500000000) := imul_nn (943765229/2000000000) (238641061/500000000) hp4 hs4 (by norm_num)
  have hS4 : (7824344713/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3153745979/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15114092513/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3053338397/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (2009137/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2017231/1048576) := imul_nn (2009137/1048576) (2017231/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (983/512) (4047/1048576) (by norm_num) hx5
  have hc5 : (-3457029241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-423058761/1250000000) := cos_encl2 _ (983/512) (isub (-3457029241/10000000000) (-423058761/1250000000) (imul_py (-855190601/2500000000) (-136829477/400000000) pt240.1 hd5.1 (by norm_num)) (imul_px (-36266837/10000000000) (36266837/10000000000) pt240.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2345862381/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4704962257/5000000000) := sin_encl2 _ (983/512) (iadd (2345862381/2500000000) (4704962257/5000000000) (imul_nn (375866081/400000000) (9396722013/10000000000) pt240.2 hd5.1 (by norm_num)) (imul_nx (-13202501/10000000000) (13202501/10000000000) pt240.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1470196449/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1421353227/10000000000) := imul_px (-1470196449/10000000000) (-1421353227/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3940704429/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (500228543/1250000000) := imul_nn (3940704429/10000000000) (500228543/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (14178492977/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3586844167/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9527398471/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19268520329/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2236941/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2246131/1048576) := imul_nn (2236941/1048576) (2246131/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2189/1024) (4595/1048576) (by norm_num) hx6
  have hc6 : (-1351788373/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1333292293/2500000000) := cos_encl2 _ (2189/1024) (isub (-1351788373/2500000000) (-1333292293/2500000000) (imul_py (-2685093557/5000000000) (-107402711/200000000) pt241.1 hd6.1 (by norm_num)) (imul_px (-18483189/5000000000) (18483189/5000000000) pt241.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4206044719/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8459236189/10000000000) := sin_encl2 _ (2189/1024) (iadd (4206044719/5000000000) (8459236189/10000000000) (imul_nn (1687124463/2000000000) (527231457/625000000) pt241.2 hd6.1 (by norm_num)) (imul_nx (-23532877/10000000000) (23532877/10000000000) pt241.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-521814373/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1015039671/5000000000) := imul_px (-521814373/2500000000) (-1015039671/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1601037623/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3265415739/10000000000) := imul_nn (1601037623/5000000000) (3265415739/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2418247097/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6158648663/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5564218047/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5633484017/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1214569/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1219479/524288) := imul_nn (1214569/524288) (1219479/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2377/1024) (2455/524288) (by norm_num) hx7
  have hc7 : (-1370847593/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1357134279/2000000000) := cos_encl2 _ (2377/1024) (isub (-1370847593/2000000000) (-1357134279/2000000000) (imul_py (-1363998413/2000000000) (-1363983459/2000000000) pt242.1 hd7.1 (by norm_num)) (imul_px (-342459/100000000) (342459/100000000) pt242.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1820378513/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (459091501/625000000) := sin_encl2 _ (2377/1024) (iadd (1820378513/2500000000) (459091501/625000000) (imul_nn (457090559/625000000) (1828382281/2500000000) pt242.2 hd7.1 (by norm_num)) (imul_nx (-7983723/2500000000) (7983723/2500000000) pt242.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-76181763/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1188507561/5000000000) := imul_px (-76181763/312500000) (-1188507561/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1275354199/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2612528607/10000000000) := imul_nn (1275354199/5000000000) (2612528607/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (9653419069/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2485070551/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12403790293/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1005858587/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2595597/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2606323/1048576) := imul_nn (2595597/1048576) (2606323/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (635/256) (5363/1048576) (by norm_num) hx8
  have hc8 : (-7924430077/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-982689957/1250000000) := cos_encl2 _ (635/256) (isub (-7924430077/10000000000) (-982689957/1250000000) (imul_py (-1578605297/2000000000) (-493307703/625000000) pt243.1 hd8.1 (by norm_num)) (imul_px (-3925449/1250000000) (3925449/1250000000) pt243.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6099593767/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3090206359/5000000000) := sin_encl2 _ (635/256) (iadd (6099593767/10000000000) (3090206359/5000000000) (imul_nn (383747693/625000000) (6140043397/10000000000) pt243.2 hd8.1 (by norm_num)) (imul_nx (-40369321/10000000000) (40369321/10000000000) pt243.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2625437529/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2562620921/10000000000) := imul_px (-2625437529/10000000000) (-2562620921/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (994142817/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1023814163/5000000000) := imul_nn (994142817/5000000000) (1023814163/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (351399077/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7377661283/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1339793311/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27194093001/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2742883/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2753949/1048576) := imul_nn (2742883/1048576) (2753949/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (671/256) (5533/1048576) (by norm_num) hx9
  have hc9 : (-8701953383/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1729869873/2000000000) := cos_encl2 _ (671/256) (isub (-8701953383/10000000000) (-1729869873/2000000000) (imul_py (-1735142353/2000000000) (-8675590983/10000000000) pt244.1 hd9.1 (by norm_num)) (imul_px (-13120809/5000000000) (13120809/5000000000) pt244.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (98545643/200000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (313681831/625000000) := sin_encl2 _ (671/256) (iadd (98545643/200000000) (313681831/625000000) (imul_nn (994612221/2000000000) (4973130341/10000000000) pt244.2 hd9.1 (by norm_num)) (imul_nx (-9155791/2000000000) (9155791/2000000000) pt244.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-541633581/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2645982191/10000000000) := imul_px (-541633581/2000000000) (-2645982191/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1507338907/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1561953791/10000000000) := imul_nn (1507338907/10000000000) (1561953791/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (863962727/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1182919773/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28303205127/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3594505849/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2874687/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2886337/1048576) := imul_nn (2874687/1048576) (2886337/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2813/1024) (5825/1048576) (by norm_num) hx10
  have hc10 : (-2313288713/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-368412321/400000000) := cos_encl2 _ (2813/1024) (isub (-2313288713/2500000000) (-368412321/400000000) (imul_py (-4615901331/5000000000) (-1846332043/2000000000) pt245.1 hd10.1 (by norm_num)) (imul_px (-2135219/1000000000) (2135219/1000000000) pt245.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3792329289/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (15579827/40000000) := sin_encl2 _ (2813/1024) (iadd (3792329289/10000000000) (15579827/40000000) (imul_nn (768722673/2000000000) (1921836337/5000000000) pt245.2 hd10.1 (by norm_num)) (imul_nx (-12821019/2500000000) (12821019/2500000000) pt245.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1361476079/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-532404177/2000000000) := imul_px (-1361476079/5000000000) (-532404177/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (17126293/156250000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (229235997/2000000000) := imul_nn (17126293/156250000) (229235997/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1596861477/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2069658207/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (29399287879/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (29902226777/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1496839/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1502969/524288) := imul_nn (1496839/524288) (1502969/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5859/2048) (3065/524288) (by norm_num) hx11
  have hc11 : (-1203083667/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9592108929/10000000000) := cos_encl2 _ (5859/2048) (isub (-1203083667/1250000000) (-9592108929/10000000000) (imul_py (-2402117807/2500000000) (-9608307037/10000000000) pt246.1 hd11.1 (by norm_num)) (imul_px (-4049527/2500000000) (4049527/2500000000) pt246.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2714571923/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (706740493/2500000000) := sin_encl2 _ (5859/2048) (iadd (2714571923/10000000000) (706740493/2500000000) (imul_nn (2770743273/10000000000) (1385395311/5000000000) pt246.2 hd11.1 (by norm_num)) (imul_nx (-1123427/200000000) (1123427/200000000) pt246.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-269244091/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2633529141/10000000000) := imul_px (-269244091/1000000000) (-2633529141/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (372645073/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (79082489/1000000000) := imul_nn (372645073/5000000000) (79082489/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (-1095579433/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-281935467/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1205783121/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (30693051667/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3102181/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3114523/1048576) := imul_nn (3102181/1048576) (3114523/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6071/2048) (6171/1048576) (by norm_num) hx12
  have hc12 : (-4926860867/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4916399531/5000000000) := cos_encl2 _ (6071/2048) (isub (-4926860867/5000000000) (-4916399531/5000000000) (imul_py (-9843345629/10000000000) (-9843175167/10000000000) pt247.1 hd12.1 (by norm_num)) (imul_px (-2075221/2000000000) (2075221/2000000000) pt247.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (426286827/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (910518233/5000000000) := sin_encl2 _ (6071/2048) (iadd (426286827/2500000000) (910518233/5000000000) (imul_nn (88153831/500000000) (881553577/5000000000) pt247.2 hd12.1 (by norm_num)) (imul_nx (-1810291/312500000) (1810291/312500000) pt247.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1315998781/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-643977629/2500000000) := imul_px (-1315998781/5000000000) (-643977629/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (223349773/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (486411497/10000000000) := imul_nn (223349773/5000000000) (486411497/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-745515399/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-62795629/200000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (30591277571/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7794865791/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1601119/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1607585/524288) := imul_nn (1601119/524288) (1607585/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6267/2048) (3233/524288) (by norm_num) hx13
  have hc13 : (-9971801591/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1992313541/2000000000) := cos_encl2 _ (6267/2048) (isub (-9971801591/10000000000) (-1992313541/2000000000) (imul_py (-2491694849/2500000000) (-99665899/100000000) pt248.1 hd13.1 (by norm_num)) (imul_px (-1004439/2000000000) (1004439/2000000000) pt248.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (150592463/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (875897257/10000000000) := sin_encl2 _ (6267/2048) (iadd (150592463/2000000000) (875897257/10000000000) (imul_nn (814422043/10000000000) (814437529/10000000000) pt248.2 hd13.1 (by norm_num)) (imul_nx (-3841233/625000000) (3841233/625000000) pt248.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-127632573/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1249718897/5000000000) := imul_px (-127632573/500000000) (-1249718897/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (94462163/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (112109151/5000000000) := imul_nn (94462163/5000000000) (112109151/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1256045691/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1409804811/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (30780201897/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (15701840733/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3294759/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3307993/1048576) := imul_nn (3294759/1048576) (3307993/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (403/128) (6617/1048576) (by norm_num) hx14
  have hc14 : (-10000197681/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249891837/1250000000) := cos_encl2 _ (403/128) (isub (-10000197681/10000000000) (-1249891837/1250000000) (imul_py (-4999882871/5000000000) (-1999913327/2000000000) pt249.1 hd14.1 (by norm_num)) (imul_nx (-431939/10000000000) (431939/10000000000) pt249.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-65775541/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2671707/5000000000) := sin_encl2 _ (403/128) (iadd (-65775541/5000000000) (-2671707/5000000000) (imul_py (-6844793/1000000000) (-34223283/5000000000) pt249.2 hd14.1 (by norm_num)) (imul_nx (-3943947/625000000) (3943947/625000000) pt249.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2461094631/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-482122661/2000000000) := imul_px (-2461094631/10000000000) (-482122661/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-32375327/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1288201/10000000000) := imul_px (-32375327/10000000000) (-1288201/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4370661543/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-8049832549/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (3074782657/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6280478653/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1690289/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1697103/524288) := imul_nn (1690289/524288) (1697103/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (827/256) (3407/524288) (by norm_num) hx15
  have hc15 : (-622893691/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-995455301/1000000000) := cos_encl2 _ (827/256) (isub (-622893691/625000000) (-995455301/1000000000) (imul_py (-2490132797/2500000000) (-4980160439/5000000000) pt250.1 hd15.1 (by norm_num)) (imul_nx (-1441967/2500000000) (1441967/2500000000) pt250.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-476159133/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3291383/40000000) := sin_encl2 _ (827/256) (iadd (-476159133/5000000000) (-3291383/40000000) (imul_py (-887591379/10000000000) (-887572637/10000000000) pt250.2 hd15.1 (by norm_num)) (imul_nx (-64726887/10000000000) (64726887/10000000000) pt250.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-472896079/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1156125129/5000000000) := imul_px (-472896079/2000000000) (-1156125129/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-22593521/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-191131163/10000000000) := imul_px (-22593521/1000000000) (-191131163/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-11105803481/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10362082807/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (190761821/62500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (15605631051/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (865367/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (868777/262144) := imul_nn (865367/262144) (868777/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3387/1024) (1705/262144) (by norm_num) hx16
  have hc16 : (-197464887/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1970307631/2000000000) := cos_encl2 _ (3387/1024) (isub (-197464887/200000000) (-1970307631/2000000000) (imul_py (-2465623889/2500000000) (-9862286949/10000000000) pt251.1 hd16.1 (by norm_num)) (imul_nx (-5374397/5000000000) (5374397/5000000000) pt251.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1716774889/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-397111857/2500000000) := sin_encl2 _ (3387/1024) (iadd (-1716774889/10000000000) (-397111857/2500000000) (imul_py (-1652628637/10000000000) (-20657421/125000000) pt251.2 hd16.1 (by norm_num)) (imul_nx (-16036563/2500000000) (16036563/2500000000) pt251.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1131726293/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-442015803/2000000000) := imul_px (-1131726293/5000000000) (-442015803/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (-98393153/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-89087467/2500000000) := imul_px (-98393153/2500000000) (-89087467/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-13369256067/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6286080911/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (7532079687/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (15427456117/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (1768523/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1775541/524288) := imul_nn (1768523/524288) (1775541/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3461/1024) (3509/524288) (by norm_num) hx17
  have hc17 : (-9733227871/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9701414253/10000000000) := cos_encl2 _ (3461/1024) (isub (-9733227871/10000000000) (-9701414253/10000000000) (imul_py (-1943485977/2000000000) (-9717212239/10000000000) pt252.1 hd17.1 (by norm_num)) (imul_nx (-7898993/5000000000) (7898993/5000000000) pt252.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-606363029/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2295323939/10000000000) := sin_encl2 _ (3461/1024) (iadd (-606363029/2500000000) (-2295323939/10000000000) (imul_py (-1180207231/5000000000) (-2360361593/10000000000) pt252.2 hd17.1 (by norm_num)) (imul_nx (-32518827/5000000000) (32518827/5000000000) pt252.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-21606339/100000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2106424181/10000000000) := imul_px (-21606339/100000000) (-2106424181/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-538414813/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-498373301/10000000000) := imul_px (-538414813/10000000000) (-498373301/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-15529889967/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-14678586003/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (5917980787/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (30356538933/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3608515/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3622973/1048576) := imul_nn (3608515/1048576) (3622973/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3531/1024) (7229/1048576) (by norm_num) hx18
  have hc18 : (-1910862821/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2378116391/2500000000) := cos_encl2 _ (3531/1024) (isub (-1910862821/2000000000) (-2378116391/2500000000) (imul_py (-4766751557/5000000000) (-1906655311/2000000000) pt253.1 hd18.1 (by norm_num)) (imul_nx (-20810991/10000000000) (20810991/10000000000) pt253.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-771096681/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-738216229/2500000000) := sin_encl2 _ (3531/1024) (iadd (-771096681/2500000000) (-738216229/2500000000) (imul_py (-3018661689/10000000000) (-3018589951/10000000000) pt253.2 hd18.1 (by norm_num)) (imul_nx (-13145007/2000000000) (13145007/2000000000) pt253.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2057483123/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2002730087/10000000000) := imul_px (-2057483123/10000000000) (-2002730087/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-332105139/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-621688601/10000000000) := imul_px (-332105139/5000000000) (-621688601/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-1758737309/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-1668131609/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (28925693657/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (7433712583/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (229751/65536) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (230665/65536) := imul_nn (229751/65536) (230665/65536) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3597/1024) (457/65536) (by norm_num) hx19
  have hc19 : (-4672284243/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9293765741/10000000000) := cos_encl2 _ (3597/1024) (isub (-4672284243/5000000000) (-9293765741/10000000000) (imul_py (-1863856081/2000000000) (-4659526911/5000000000) pt254.1 hd19.1 (by norm_num)) (imul_nx (-25288081/10000000000) (25288081/10000000000) pt254.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3691418337/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3561358511/10000000000) := sin_encl2 _ (3597/1024) (iadd (-3691418337/10000000000) (-3561358511/10000000000) (imul_py (-362643251/1000000000) (-1813172169/5000000000) pt254.2 hd19.1 (by norm_num)) (imul_nx (-64985827/10000000000) (64985827/10000000000) pt254.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1955337339/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-475119999/2500000000) := imul_px (-1955337339/10000000000) (-475119999/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-193105977/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-364130687/5000000000) := imul_px (-193105977/2500000000) (-364130687/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-19542710429/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-9290898043/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (28153269749/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (14503294479/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3739877/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3754779/1048576) := imul_nn (3739877/1048576) (3754779/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7319/2048) (7451/1048576) (by norm_num) hx20
  have hc20 : (-9110484939/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1131341927/1250000000) := cos_encl2 _ (7319/2048) (isub (-9110484939/10000000000) (-1131341927/1250000000) (imul_py (-4540362403/5000000000) (-9080495549/10000000000) pt255.1 hd20.1 (by norm_num)) (imul_nx (-29760133/10000000000) (29760133/10000000000) pt255.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-850531311/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1030874673/2500000000) := sin_encl2 _ (7319/2048) (iadd (-850531311/2000000000) (-1030874673/2500000000) (imul_py (-1047032623/2500000000) (-837604951/2000000000) pt255.2 hd20.1 (by norm_num)) (imul_nx (-64526063/10000000000) (64526063/10000000000) pt255.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-463777419/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-72012371/400000000) := imul_px (-463777419/2500000000) (-72012371/400000000) hp20 hc20 (by norm_num)
  have hi20 : (-865941207/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-820217651/10000000000) := imul_px (-865941207/10000000000) (-820217651/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-4279564021/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20382105361/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (13643664271/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (28186371307/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (950145/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (953983/262144) := imul_nn (950145/262144) (953983/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3719/1024) (1919/262144) (by norm_num) hx21
  have hc21 : (-4428325399/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4393739777/5000000000) := cos_encl2 _ (3719/1024) (isub (-4428325399/5000000000) (-4393739777/5000000000) (imul_py (-1102772921/1250000000) (-1102743373/1250000000) pt256.1 hd21.1 (by norm_num)) (imul_nx (-3446743/1000000000) (3446743/1000000000) pt256.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-37288963/78125000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4643697211/10000000000) := sin_encl2 _ (3719/1024) (iadd (-37288963/78125000) (-4643697211/10000000000) (imul_py (-4708405317/10000000000) (-2354139579/5000000000) pt256.2 hd21.1 (by norm_num)) (imul_nx (-64581947/10000000000) (64581947/10000000000) pt256.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-878639767/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-851285353/5000000000) := imul_px (-878639767/5000000000) (-851285353/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-118378169/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-899714507/10000000000) := imul_px (-118378169/1250000000) (-899714507/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-23155099639/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-22084676067/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (2634030319/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (34108321/12500000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3859009/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3874239/1048576) := imul_nn (3859009/1048576) (3874239/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (59/16) (7615/1048576) (by norm_num) hx22
  have hc22 : (-8584270587/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8508635121/10000000000) := cos_encl2 _ (59/16) (isub (-8584270587/10000000000) (-8508635121/10000000000) (imul_py (-8546565541/10000000000) (-8546340167/10000000000) pt257.1 hd22.1 (by norm_num)) (imul_nx (-18852523/5000000000) (18852523/5000000000) pt257.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-5254004861/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-51297337/100000000) := sin_encl2 _ (59/16) (iadd (-5254004861/10000000000) (-51297337/100000000) (imul_py (-5191937737/10000000000) (-648975103/1250000000) pt257.2 hd22.1 (by norm_num)) (imul_nx (-15516781/2500000000) (15516781/2500000000) pt257.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1661657923/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-803858891/5000000000) := imul_px (-1661657923/10000000000) (-803858891/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-63563633/625000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-6057937/62500000) := imul_px (-63563633/625000000) (-6057937/62500000) hp22 hs22 (by norm_num)
  have hS22 : (-12408378781/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-23692393849/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (12661642531/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (41120917/15625000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3914541/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3930323/1048576) := imul_nn (3914541/1048576) (3930323/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7661/2048) (7891/1048576) (by norm_num) hx23
  have hc23 : (-4150351601/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4107796877/5000000000) := cos_encl2 _ (7661/2048) (isub (-4150351601/5000000000) (-4107796877/5000000000) (imul_py (-41291327/50000000) (-2064507889/2500000000) pt258.1 hd23.1 (by norm_num)) (imul_nx (-21218901/5000000000) (21218901/5000000000) pt258.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1425347329/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5576935403/10000000000) := sin_encl2 _ (7661/2048) (iadd (-1425347329/2500000000) (-5576935403/10000000000) (imul_py (-5639242201/10000000000) (-2819541259/5000000000) pt258.2 hd23.1 (by norm_num)) (imul_nx (-12429423/2000000000) (12429423/2000000000) pt258.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1569268877/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1515591773/10000000000) := imul_px (-1569268877/10000000000) (-1515591773/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-1077862031/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1028818813/10000000000) := imul_px (-1077862031/10000000000) (-1028818813/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-26386026439/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-12603992811/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (24245423031/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (25288568067/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3967675/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3983685/1048576) := imul_nn (3967675/1048576) (3983685/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7765/2048) (8005/1048576) (by norm_num) hx24
  have hc24 : (-2001892641/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-24734211/31250000) := cos_encl2 _ (7765/2048) (isub (-2001892641/2500000000) (-24734211/31250000) (imul_py (-7961375041/10000000000) (-7961143043/10000000000) pt259.1 hd24.1 (by norm_num)) (imul_nx (-46195523/10000000000) (46195523/10000000000) pt259.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-1222387193/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5990202763/10000000000) := sin_encl2 _ (7765/2048) (iadd (-1222387193/2000000000) (-5990202763/10000000000) (imul_py (-6051157531/10000000000) (-6050981197/10000000000) pt259.2 hd24.1 (by norm_num)) (imul_nx (-30389217/5000000000) (30389217/5000000000) pt259.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1480007369/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-713505853/5000000000) := imul_px (-1480007369/10000000000) (-713505853/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-564822389/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-269998299/2500000000) := imul_px (-564822389/5000000000) (-269998299/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (-1741627113/625000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-1664687333/625000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (23115778253/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (24208574871/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (2009137/524288) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (2017231/524288) := imul_nn (2009137/524288) (2017231/524288) hT hL25 (by norm_num)
  have hd25 := dtrig _ (983/256) (4047/524288) (by norm_num) hx25
  have hc25 : (-7709301009/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1902456157/2500000000) := cos_encl2 _ (983/256) (isub (-7709301009/10000000000) (-1902456157/2500000000) (imul_py (-7659676917/10000000000) (-95743109/125000000) pt260.1 hd25.1 (by norm_num)) (imul_nx (-12406023/2500000000) (12406023/2500000000) pt260.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6487916027/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1592368449/2500000000) := sin_encl2 _ (983/256) (iadd (-6487916027/10000000000) (-1592368449/2500000000) (imul_py (-257151627/400000000) (-1607149787/2500000000) pt260.2 hd25.1 (by norm_num)) (imul_nx (-7390669/1250000000) (7390669/1250000000) pt260.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-697155701/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1342138153/10000000000) := imul_px (-697155701/5000000000) (-1342138153/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-117341057/1000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-224675711/2000000000) := imul_px (-117341057/1000000000) (-224675711/2000000000) hp25 hs25 (by norm_num)
  have hS25 : (-2926034521/1000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-27977135481/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (21942367683/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (5771299079/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2971773/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (4067419/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4083621/1048576) := imul_nn (4067419/1048576) (4083621/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (995/256) (8101/1048576) (by norm_num) hx26
  have hc26 : (-7402409403/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3648709691/5000000000) := cos_encl2 _ (995/256) (isub (-7402409403/10000000000) (-3648709691/5000000000) (imul_py (-1837506017/2500000000) (-7349804717/10000000000) pt261.1 hd26.1 (by norm_num)) (imul_nx (-10477067/2000000000) (10477067/2000000000) pt261.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6837429167/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-420228651/625000000) := sin_encl2 _ (995/256) (iadd (-6837429167/10000000000) (-420228651/625000000) (imul_py (-6780644971/10000000000) (-1695110653/2500000000) pt261.2 hd26.1 (by norm_num)) (imul_nx (-14196049/2500000000) (14196049/2500000000) pt261.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1311199689/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1260114177/10000000000) := imul_px (-1311199689/10000000000) (-1260114177/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1211123907/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-145129683/1250000000) := imul_px (-1211123907/10000000000) (-145129683/1250000000) hp26 hs26 (by norm_num)
  have hS26 : (-30571544899/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-14618624829/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (80981421/39062500) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (5481039713/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (182049/1048576) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (4114325/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4130923/1048576) := imul_nn (4114325/1048576) (4130923/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2013/512) (8299/1048576) (by norm_num) hx27
  have hc27 : (-7094336271/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3490834029/5000000000) := cos_encl2 _ (2013/512) (isub (-7094336271/10000000000) (-3490834029/5000000000) (imul_py (-3519056191/5000000000) (-7037891947/10000000000) pt262.1 hd27.1 (by norm_num)) (imul_nx (-56223889/10000000000) (56223889/10000000000) pt262.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3579786903/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7047944421/10000000000) := sin_encl2 _ (2013/512) (iadd (-3579786903/5000000000) (-7047944421/10000000000) (imul_py (-7103870361/10000000000) (-3551823933/5000000000) pt262.2 hd27.1 (by norm_num)) (imul_nx (-11140689/2000000000) (11140689/2000000000) pt262.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-49267457/400000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1181311157/10000000000) := imul_px (-49267457/400000000) (-1181311157/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1243012669/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1192525241/10000000000) := imul_px (-1243012669/10000000000) (-1192525241/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-7950807831/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-6083712163/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (19488231107/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (20731633611/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (357131/2097152) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (2079939/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2088253/524288) := imul_nn (2079939/524288) (2088253/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8141/2048) (4157/524288) (by norm_num) hx28
  have hc28 : (-3390774169/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6663943711/10000000000) := cos_encl2 _ (8141/2048) (isub (-3390774169/5000000000) (-6663943711/10000000000) (imul_py (-3361425843/5000000000) (-6722640363/10000000000) pt263.1 hd28.1 (by norm_num)) (imul_nx (-14674163/2500000000) (14674163/2500000000) pt263.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-372811361/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3674692789/5000000000) := sin_encl2 _ (8141/2048) (iadd (-372811361/500000000) (-3674692789/5000000000) (imul_py (-7402922749/10000000000) (-7402690049/10000000000) pt263.2 hd28.1 (by norm_num)) (imul_nx (-53304471/10000000000) (53304471/10000000000) pt263.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1154852457/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-69103863/625000000) := imul_px (-1154852457/10000000000) (-69103863/625000000) hp28 hc28 (by norm_num)
  have hi28 : (-317436443/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-304847073/2500000000) := imul_px (-317436443/2500000000) (-304847073/2500000000) hp28 hs28 (by norm_num)
  have hS28 : (-32958083781/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-31524222623/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3643697067/2000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (19512245319/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (350535/2097152) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (131373/32768) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (131891/32768) := imul_nn (131373/32768) (131891/32768) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8227/2048) (259/32768) (by norm_num) hx29
  have hc29 : (-1293368773/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3172629651/5000000000) := cos_encl2 _ (8227/2048) (isub (-1293368773/2000000000) (-3172629651/5000000000) (imul_py (-6406151639/10000000000) (-800743941/1250000000) pt264.1 hd29.1 (by norm_num)) (imul_nx (-30346113/5000000000) (30346113/5000000000) pt264.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-966156951/1250000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7627746627/10000000000) := sin_encl2 _ (8227/2048) (iadd (-966156951/1250000000) (-7627746627/10000000000) (imul_py (-7678621047/10000000000) (-1919595297/2500000000) pt264.2 hd29.1 (by norm_num)) (imul_nx (-50634561/10000000000) (50634561/10000000000) pt264.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1080920751/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1033058983/10000000000) := imul_px (-1080920751/10000000000) (-1033058983/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-322982623/2500000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-62092909/500000000) := imul_px (-322982623/2500000000) (-62092909/500000000) hp29 hs29 (by norm_num)
  have hS29 : (-8509751133/2500000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-16278640803/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (16926554843/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (18270387139/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (167625/1048576) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1377113/8388608) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4246261/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4263179/1048576) := imul_nn (4246261/1048576) (4263179/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4155/1024) (8459/1048576) (by norm_num) hx30
  have hc30 : (-769221239/1250000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1205119379/2000000000) := cos_encl2 _ (4155/1024) (isub (-769221239/1250000000) (-1205119379/2000000000) (imul_py (-6089782483/10000000000) (-1522396081/2500000000) pt265.1 hd30.1 (by norm_num)) (imul_nx (-63987429/10000000000) (63987429/10000000000) pt265.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3990498147/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7882484047/10000000000) := sin_encl2 _ (4155/1024) (iadd (-3990498147/5000000000) (-7882484047/10000000000) (imul_py (-396593461/500000000) (-7931611121/10000000000) pt265.2 hd30.1 (by norm_num)) (imul_nx (-24563537/5000000000) (24563537/5000000000) pt265.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-25255789/250000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-481624927/5000000000) := imul_px (-25255789/250000000) (-481624927/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-655098781/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-630045599/5000000000) := imul_px (-655098781/5000000000) (-630045599/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-8762309023/2500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-1676026573/500000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (15616357281/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (17010295941/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1317505/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (338333/2097152) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (2143599/524288) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (2152081/524288) := imul_nn (2143599/524288) (2152081/524288) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4195/1024) (4241/524288) (by norm_num) hx31
  have hc31 : (-5841413307/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1141830383/2000000000) := cos_encl2 _ (4195/1024) (isub (-5841413307/10000000000) (-1141830383/2000000000) (imul_py (-5775377087/10000000000) (-1155037627/2000000000) pt266.1 hd31.1 (by norm_num)) (imul_nx (-3301811/500000000) (3301811/500000000) pt266.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-4105178747/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8116655599/10000000000) := sin_encl2 _ (4195/1024) (iadd (-4105178747/5000000000) (-8116655599/10000000000) (imul_py (-816364009/1000000000) (-8163373003/10000000000) pt266.2 hd31.1 (by norm_num)) (imul_nx (-11679351/2500000000) (11679351/2500000000) pt266.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-942393727/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-224168187/2500000000) := imul_px (-942393727/10000000000) (-224168187/2500000000) hp31 hc31 (by norm_num)
  have hi31 : (-331143723/2500000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-159349059/1250000000) := imul_px (-331143723/2500000000) (-159349059/1250000000) hp31 hs31 (by norm_num)
  have hS31 : (-35991629819/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-2151075263/625000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (14291782389/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (15735503469/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2590297/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2661395/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (4326337/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4343871/1048576) := imul_nn (4326337/1048576) (4343871/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8467/2048) (8767/1048576) (by norm_num) hx32
  have hc32 : (-5534456047/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1078844253/2000000000) := cos_encl2 _ (8467/2048) (isub (-5534456047/10000000000) (-1078844253/2000000000) (imul_py (-5464434153/10000000000) (-5464243159/10000000000) pt267.1 hd32.1 (by norm_num)) (imul_nx (-35010947/5000000000) (35010947/5000000000) pt267.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-8420647647/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-2082245039/2500000000) := sin_encl2 _ (8467/2048) (iadd (-8420647647/10000000000) (-2082245039/2500000000) (imul_py (-8374960263/10000000000) (-418733377/500000000) pt267.2 hd32.1 (by norm_num)) (imul_nx (-5710923/1250000000) (5710923/1250000000) pt267.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-175587817/2000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-166566791/2000000000) := imul_px (-175587817/2000000000) (-166566791/2000000000) hp32 hc32 (by norm_num)
  have hi32 : (-667889999/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-642971167/5000000000) := imul_px (-667889999/5000000000) (-642971167/5000000000) hp32 hs32 (by norm_num)
  have hS32 : (-4608696113/1250000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-35250038163/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (12956002391/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (2889912227/2000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (636921/4194304) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1309121/8388608) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (1091313/262144) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (1095695/262144) := imul_nn (1091313/262144) (1095695/262144) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8543/2048) (2191/262144) (by norm_num) hx33
  have hc33 : (-261079901/500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-634766217/1250000000) := cos_encl2 _ (8543/2048) (isub (-261079901/500000000) (-634766217/1250000000) (imul_py (-2574976909/5000000000) (-2574886969/5000000000) pt268.1 hd33.1 (by norm_num)) (imul_nx (-35822101/5000000000) (35822101/5000000000) pt268.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-4307486421/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8528586793/10000000000) := sin_encl2 _ (8543/2048) (iadd (-4307486421/5000000000) (-8528586793/10000000000) (imul_py (-8571929519/10000000000) (-2142907529/2500000000) pt268.2 hd33.1 (by norm_num)) (imul_nx (-43043323/10000000000) (43043323/10000000000) pt268.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-814879373/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-48195831/625000000) := imul_px (-814879373/10000000000) (-48195831/625000000) hp33 hc33 (by norm_num)
  have hi33 : (-672223679/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1295098311/10000000000) := imul_px (-672223679/5000000000) (-1295098311/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-37684448277/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-36021171459/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (11611555033/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (1644307853/1250000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2507013/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (1288523/8388608) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (2201261/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2210131/524288) := imul_nn (2201261/524288) (2210131/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (1077/256) (4435/524288) (by norm_num) hx34
  have hc34 : (-4915222021/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2383507243/5000000000) := cos_encl2 _ (1077/256) (isub (-4915222021/10000000000) (-2383507243/5000000000) (imul_py (-4841204859/10000000000) (-151282239/312500000) pt269.1 hd34.1 (by norm_num)) (imul_nx (-37008581/5000000000) (37008581/5000000000) pt269.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8790965653/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1741749641/2000000000) := sin_encl2 _ (1077/256) (iadd (-8790965653/10000000000) (-1741749641/2000000000) (imul_py (-8750013459/10000000000) (-8749700399/10000000000) pt269.2 hd34.1 (by norm_num)) (imul_nx (-20476097/5000000000) (20476097/5000000000) pt269.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-47187333/625000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-712333159/10000000000) := imul_px (-47187333/625000000) (-712333159/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-135032671/1000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-40667029/312500000) := imul_px (-135032671/1000000000) (-40667029/312500000) hp34 hs34 (by norm_num)
  have hS34 : (-7687889121/2000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-18366752309/5000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (10261228323/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (1481639737/1250000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2468143/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (39651/262144) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (1109569/262144) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (1114047/262144) := imul_nn (1109569/262144) (1114047/262144) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4343/1024) (2239/262144) (by norm_num) hx35
  have hc35 : (-1153866737/2500000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-278943313/625000000) := cos_encl2 _ (4343/1024) (isub (-1153866737/2500000000) (-278943313/625000000) (imul_py (-2269681383/5000000000) (-453919719/1000000000) pt102.1 hd35.1 (by norm_num)) (imul_nx (-38052091/5000000000) (38052091/5000000000) pt102.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8949112687/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8871245311/10000000000) := sin_encl2 _ (4343/1024) (iadd (-8949112687/10000000000) (-8871245311/10000000000) (imul_py (-8910341503/10000000000) (-1782003299/2000000000) pt102.2 hd35.1 (by norm_num)) (imul_nx (-2423199/625000000) (2423199/625000000) pt102.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-34905983/500000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-13131561/200000000) := imul_px (-34905983/500000000) (-13131561/200000000) hp35 hc35 (by norm_num)
  have hi35 : (-338403003/2500000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1305073619/10000000000) := imul_px (-338403003/2500000000) (-1305073619/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-7827513053/2000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-9347520667/2500000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (8907616311/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (10548044277/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2430945/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2499969/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (4473623/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4491497/1048576) := imul_nn (4473623/1048576) (4491497/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8755/2048) (8937/1048576) (by norm_num) hx36
  have hc36 : (-2156922197/5000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4159284777/10000000000) := cos_encl2 _ (8755/2048) (isub (-2156922197/5000000000) (-4159284777/10000000000) (imul_py (-169465661/400000000) (-2118243823/5000000000) pt270.1 hd36.1 (by norm_num)) (imul_nx (-77202869/10000000000) (77202869/10000000000) pt270.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-4547151147/5000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-9021755607/10000000000) := sin_encl2 _ (8755/2048) (iadd (-4547151147/5000000000) (-9021755607/10000000000) (imul_py (-9058193451/10000000000) (-181157289/200000000) pt270.2 hd36.1 (by norm_num)) (imul_nx (-36108843/10000000000) (36108843/10000000000) pt270.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-80350617/1250000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-301331059/5000000000) := imul_px (-80350617/1250000000) (-301331059/5000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1355139841/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-130721281/1000000000) := imul_px (-1355139841/10000000000) (-130721281/1000000000) hp36 hs36 (by norm_num)
  have hS36 : (-39780370201/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-18996372393/5000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (755247647/1000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (9240831467/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (299413/2097152) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (615961/4194304) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (2253945/524288) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (2262919/524288) := imul_nn (2253945/524288) (2262919/524288) hT hL37 (by norm_num)
  have hd37 := dtrig _ (4411/1024) (4487/524288) (by norm_num) hx37
  have hc37 : (-2008378517/5000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-1929639417/5000000000) := cos_encl2 _ (4411/1024) (isub (-2008378517/5000000000) (-1929639417/5000000000) (imul_py (-787618009/2000000000) (-3937945823/10000000000) pt271.1 hd37.1 (by norm_num)) (imul_nx (-78666989/10000000000) (78666989/10000000000) pt271.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-9225626163/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-9157883033/10000000000) := sin_encl2 _ (4411/1024) (iadd (-9225626163/10000000000) (-9157883033/10000000000) (imul_py (-287247591/312500000) (-2297896571/2500000000) pt271.2 hd37.1 (by norm_num)) (imul_nx (-33703251/10000000000) (33703251/10000000000) pt271.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-294943533/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-13774851/250000000) := imul_px (-294943533/5000000000) (-13774851/250000000) hp37 hc37 (by norm_num)
  have hi37 : (-1354843597/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1307482353/10000000000) := imul_px (-1354843597/10000000000) (-1307482353/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-40370257267/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-19271869413/5000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (6197632873/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (3966674557/5000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (590279/4194304) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2429183/16777216) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (141907/32768) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (142477/32768) := imul_nn (141907/32768) (142477/32768) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8887/2048) (285/32768) (by norm_num) hx38
  have hc38 : (-1862706689/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-356328857/1000000000) := cos_encl2 _ (8887/2048) (isub (-1862706689/5000000000) (-356328857/1000000000) (imul_py (-3644419897/10000000000) (-3644282051/10000000000) pt272.1 hd38.1 (by norm_num)) (imul_nx (-80993481/10000000000) (80993481/10000000000) pt272.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-2335989577/2500000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-928021133/1000000000) := sin_encl2 _ (8887/2048) (iadd (-2335989577/2500000000) (-928021133/1000000000) (imul_py (-931226093/1000000000) (-2327977177/2500000000) pt272.2 hd38.1 (by norm_num)) (imul_nx (-15848689/5000000000) (15848689/5000000000) pt272.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-539404801/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-250737001/5000000000) := imul_px (-539404801/10000000000) (-250737001/5000000000) hp38 hc38 (by norm_num)
  have hi38 : (-270583447/2000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1306036439/10000000000) := imul_px (-270583447/2000000000) (-1306036439/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-10227415517/2500000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-9761303207/2500000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (2422357819/5000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (265092507/400000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2328285/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (598973/4194304) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (4573813/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4592011/1048576) := imul_nn (4573813/1048576) (4592011/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8951/2048) (9099/1048576) (by norm_num) hx39
  have hc39 : (-3433435379/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-3269797927/10000000000) := cos_encl2 _ (8951/2048) (isub (-3433435379/10000000000) (-3269797927/10000000000) (imul_py (-837919937/2500000000) (-1675776779/5000000000) pt273.1 hd39.1 (by norm_num)) (imul_nx (-81755631/10000000000) (81755631/10000000000) pt273.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-9450668027/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-9392145023/10000000000) := sin_encl2 _ (8951/2048) (iadd (-9450668027/10000000000) (-9392145023/10000000000) (imul_py (-2355395971/2500000000) (-4710614583/5000000000) pt273.2 hd39.1 (by norm_num)) (imul_nx (-29084143/10000000000) (29084143/10000000000) pt273.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-245158087/5000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-5672143/125000000) := imul_px (-245158087/5000000000) (-5672143/125000000) hp39 hc39 (by norm_num)
  have hi39 : (-674807427/5000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-325852489/2500000000) := imul_px (-674807427/5000000000) (-325852489/2500000000) hp39 hs39 (by norm_num)
  have hS39 : (-20699989121/5000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-9874746067/2500000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (218443799/625000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (5323902719/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (2296725/16777216) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2363883/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (4605421/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4623891/1048576) := imul_nn (4605421/1048576) (4623891/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (9013/2048) (9235/1048576) (by norm_num) hx40
  have hc40 : (-3148796911/10000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1490505933/5000000000) := cos_encl2 _ (9013/2048) (isub (-3148796911/10000000000) (-1490505933/5000000000) (imul_py (-191560239/625000000) (-3064844953/10000000000) pt274.1 hd40.1 (by norm_num)) (imul_nx (-83833087/10000000000) (83833087/10000000000) pt274.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9545711927/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-9491355367/10000000000) := sin_encl2 _ (9013/2048) (iadd (-9545711927/10000000000) (-9491355367/10000000000) (imul_py (-9518718231/10000000000) (-9518349063/10000000000) pt274.2 hd40.1 (by norm_num)) (imul_nx (-843553/312500000) (843553/312500000) pt274.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-110915117/2500000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-408087043/10000000000) := imul_px (-110915117/2500000000) (-408087043/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-3362439/25000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1299323627/10000000000) := imul_px (-3362439/25000000) (-1299323627/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-4184363871/1000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-39907071311/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (16797853/78125000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (1006144773/2500000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (566589/4194304) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (583269/4194304) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (4636249/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4654503/1048576) := imul_nn (4636249/1048576) (4654503/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (9073/2048) (9127/1048576) (by norm_num) hx41
  have hc41 : (-2868418377/10000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-2701115671/10000000000) := cos_encl2 _ (9073/2048) (isub (-2868418377/10000000000) (-2701115671/10000000000) (imul_py (-2784819771/10000000000) (-2784714277/10000000000) pt275.1 hd41.1 (by norm_num)) (imul_nx (-41799303/5000000000) (41799303/5000000000) pt275.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-4814327069/5000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-2394952783/2500000000) := sin_encl2 _ (9073/2048) (iadd (-4814327069/5000000000) (-2394952783/2500000000) (imul_py (-192088291/200000000) (-60025317/62500000) pt275.2 hd41.1 (by norm_num)) (imul_nx (-6059897/2500000000) (6059897/2500000000) pt275.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-199444237/5000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-18244057/500000000) := imul_px (-199444237/5000000000) (-18244057/500000000) hp41 hc41 (by norm_num)
  have hi41 : (-1338981503/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-258818417/2000000000) := imul_px (-1338981503/10000000000) (-258818417/2000000000) hp41 hs41 (by norm_num)
  have hS41 : (-2640157949/625000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-40271952451/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (811143681/10000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (2730487007/10000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (1118553/8388608) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2303399/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (2333167/524288) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (2342417/524288) := imul_nn (2333167/524288) (2342417/524288) hT hL42 (by norm_num)
  have hd42 := dtrig _ (2283/512) (4625/524288) (by norm_num) hx42
  have hc42 : (-2592410523/10000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-2421517599/10000000000) := cos_encl2 _ (2283/512) (isub (-2592410523/10000000000) (-2421517599/10000000000) (imul_py (-501402567/2000000000) (-2506915287/10000000000) pt276.1 hd42.1 (by norm_num)) (imul_nx (-10674711/1250000000) (10674711/1250000000) pt276.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9702760533/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4829076349/5000000000) := sin_encl2 _ (2283/512) (iadd (-9702760533/10000000000) (-4829076349/5000000000) (imul_py (-193612899/200000000) (-9680268281/10000000000) pt276.2 hd42.1 (by norm_num)) (imul_nx (-22115583/10000000000) (22115583/10000000000) pt276.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-177960271/5000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-161444889/5000000000) := imul_px (-177960271/5000000000) (-161444889/5000000000) hp42 hc42 (by norm_num)
  have hi42 : (-1332123811/10000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-40244891/312500000) := imul_px (-1332123811/10000000000) (-40244891/312500000) hp42 hs42 (by norm_num)
  have hS42 : (-21299223863/5000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-40594842229/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (-52098013/1000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (288530099/2000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (2208909/16777216) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (71087/524288) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (2347669/524288) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (2357099/524288) := imul_nn (2347669/524288) (2357099/524288) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9189/2048) (4715/524288) (by norm_num) hx43
  have hc43 : (-2324297857/10000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-429780209/2000000000) := cos_encl2 _ (9189/2048) (isub (-2324297857/10000000000) (-429780209/2000000000) (imul_py (-89465787/400000000) (-2236554227/10000000000) pt277.1 hd43.1 (by norm_num)) (imul_nx (-43826591/5000000000) (43826591/5000000000) pt277.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-9766776503/10000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-2431538351/2500000000) := sin_encl2 _ (9189/2048) (iadd (-9766776503/10000000000) (-2431538351/2500000000) (imul_py (-1218332753/1250000000) (-9746267883/10000000000) pt277.2 hd43.1 (by norm_num)) (imul_nx (-20114479/10000000000) (20114479/10000000000) pt277.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-315146183/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-35365871/1250000000) := imul_px (-315146183/10000000000) (-35365871/1250000000) hp43 hc43 (by norm_num)
  have hi43 : (-1324254687/10000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-1280557381/10000000000) := imul_px (-1324254687/10000000000) (-1280557381/10000000000) hp43 hs43 (by norm_num)
  have hS43 : (-42913593909/10000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-40877769197/10000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (-1845234817/10000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (81046557/5000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2181703/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2247171/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (1181103/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1185873/262144) := imul_nn (1181103/262144) (1185873/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (4623/1024) (2385/262144) (by norm_num) hx44
  have hc44 : (-2053751661/10000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-937627587/5000000000) := cos_encl2 _ (4623/1024) (isub (-2053751661/10000000000) (-937627587/5000000000) (imul_py (-245568009/1250000000) (-1964462763/10000000000) pt278.1 hd44.1 (by norm_num)) (imul_nx (-89207589/10000000000) (89207589/10000000000) pt278.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-4911501567/5000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-9786850271/10000000000) := sin_encl2 _ (4623/1024) (iadd (-4911501567/5000000000) (-9786850271/10000000000) (imul_py (-9805129607/10000000000) (-4902361899/5000000000) pt278.2 hd44.1 (by norm_num)) (imul_nx (-17873527/10000000000) (17873527/10000000000) pt278.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-55016651/2000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-243857493/10000000000) := imul_px (-55016651/2000000000) (-243857493/10000000000) hp44 hc44 (by norm_num)
  have hi44 : (-1315711009/10000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-127267841/1000000000) := imul_px (-1315711009/10000000000) (-127267841/1000000000) hp44 hs44 (by norm_num)
  have hS44 : (-10797169291/2500000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-4112162669/1000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-1580472913/5000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (-69411581/625000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (2155433/16777216) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (1110251/8388608) := rpow_mid 45 (by norm_num) rp173 rp174 h1 h2
  have hx45 : (1188005/262144) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (1192795/262144) := imul_nn (1188005/262144) (1192795/262144) hT hL45 (by norm_num)
  have hd45 := dtrig _ (2325/512) (2395/262144) (by norm_num) hx45
  have hc45 : (-448845289/2500000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-323052523/2000000000) := cos_encl2 _ (2325/512) (isub (-448845289/2500000000) (-323052523/2000000000) (imul_py (-1705357473/10000000000) (-852643149/5000000000) pt279.1 hd45.1 (by norm_num)) (imul_nx (-90023683/10000000000) (90023683/10000000000) pt279.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-2467273847/2500000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-393500927/400000000) := sin_encl2 _ (2325/512) (iadd (-2467273847/2500000000) (-393500927/400000000) (imul_py (-9853514901/10000000000) (-4926551831/5000000000) pt279.2 hd45.1 (by norm_num)) (imul_nx (-15580487/10000000000) (15580487/10000000000) pt279.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-47524541/2000000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-41503791/2000000000) := imul_px (-47524541/2000000000) (-41503791/2000000000) hp45 hc45 (by norm_num)
  have hi45 : (-326549203/2500000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-315966041/2500000000) := imul_px (-326549203/2500000000) (-315966041/2500000000) hp45 hs45 (by norm_num)
  have hS45 : (-43426299869/10000000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-8265829129/2000000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-2233571319/5000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (-118722473/500000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (1065023/8388608) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (1097363/8388608) := rpow_mid 46 (by norm_num) rp176 rp177 h1 h2
  have hx46 : (597471/131072) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (599841/131072) := imul_nn (597471/131072) (599841/131072) hT hL46 (by norm_num)
  have hd46 := dtrig _ (4677/1024) (1185/131072) (by norm_num) hx46
  have hc46 : (-1534444821/10000000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-1355466781/10000000000) := cos_encl2 _ (4677/1024) (isub (-1534444821/10000000000) (-1355466781/10000000000) (imul_py (-1444985329/10000000000) (-1444926273/10000000000) pt280.1 hd46.1 (by norm_num)) (imul_nx (-22364873/2500000000) (22364873/2500000000) pt280.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-4954057009/5000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-247039547/250000000) := sin_encl2 _ (4677/1024) (iadd (-4954057009/5000000000) (-247039547/250000000) (imul_py (-9895050147/10000000000) (-9894645751/10000000000) pt280.2 hd46.1 (by norm_num)) (imul_nx (-13063871/10000000000) (13063871/10000000000) pt280.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-8029189/400000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-172090923/10000000000) := imul_px (-8029189/400000000) (-172090923/10000000000) hp46 hc46 (by norm_num)
  have hi46 : (-1296138493/10000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-156821489/1250000000) := imul_px (-1296138493/10000000000) (-156821489/1250000000) hp46 hs46 (by norm_num)
  have hS46 : (-21813514797/5000000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-5187654571/1250000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-5763281131/10000000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (-907255343/2500000000) := SI_step 45 hI45 hi46 (by norm_num)
  have e1 := imul_nx (1912947623/1000000000) (20450170123/10000000000) hM hS46 (by norm_num)
  have e2 := imul_px (-6888921977/10000000000) (-4320803571/10000000000) hT hI46 (by norm_num)
  have e3 := icmul (-184671347/200000000) (-3958091229/5000000000) (((46:ℕ)):ℝ) (by positivity) hr46 (by norm_num)
  have hPR : (3006986903/10000000000) ≤ PRe 46 σ t ∧ PRe 46 σ t ≤ (4106592047/5000000000) := iadd (3006986903/10000000000) (4106592047/5000000000) (iadd (12240554253/10000000000) (2016170819/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-13036983453/2500000000) (-12353102447/2500000000) hT hS46 (by norm_num)
  have f2 := imul_nx (836376019/5000000000) (2701538031/10000000000) hM hI46 (by norm_num)
  have f3 := icmul (-29811185339/5000000000) (-3606894247/625000000) (((46:ℕ)):ℝ) (by positivity) hi46 (by norm_num)
  have hPI : (2860836109/10000000000) ≤ PIm 46 σ t ∧ PIm 46 σ t ≤ (2134302213/2500000000) := isub (2860836109/10000000000) (2134302213/2500000000) (isub (-54849471843/10000000000) (-25542580913/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3006986903/10000000000)^2 ≤ PRe 46 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2860836109/10000000000)^2 ≤ PIm 46 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 46 σ t (17/32) (69/128) (153/128) (1097363/8388608) (3006986903/10000000000) (2860836109/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp46.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (153/128) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨46, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (153/128) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (868619/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (868619/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (425/512) (1781/1048576) (by norm_num) hx2
  have hc2 : (6735636721/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (845089461/1250000000) := cos_encl2 _ (425/512) (isub (6735636721/10000000000) (845089461/1250000000) (imul_nn (6748171337/10000000000) (421761317/625000000) pt281.1 hd2.1 (by norm_num)) (imul_px (-1566827/1250000000) (1566827/1250000000) pt281.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1473673709/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7391302681/10000000000) := sin_encl2 _ (425/512) (iadd (1473673709/2000000000) (7391302681/10000000000) (imul_nn (737983029/1000000000) (922480117/1250000000) pt281.2 hd2.1 (by norm_num)) (imul_px (-2292349/2000000000) (2292349/2000000000) pt281.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4635585211/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (467811163/1000000000) := imul_nn (4635585211/10000000000) (467811163/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (5071042527/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5114449509/10000000000) := imul_nn (5071042527/10000000000) (5114449509/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14635585211/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1467811163/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5071042527/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5114449509/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (688487/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691353/524288) := imul_nn (688487/524288) (691353/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2695/2048) (1433/524288) (by norm_num) hx3
  have hc3 : (2494818257/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (636931573/2500000000) := cos_encl2 _ (2695/2048) (isub (2494818257/10000000000) (636931573/2500000000) (imul_nn (504253513/2000000000) (315159623/1250000000) pt282.1 hd3.1 (by norm_num)) (imul_px (-6612327/2500000000) (6612327/2500000000) pt282.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4835006171/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4841915477/5000000000) := sin_encl2 _ (2695/2048) (iadd (4835006171/5000000000) (4841915477/5000000000) (imul_nn (4838451787/5000000000) (4838469861/5000000000) pt282.2 hd3.1 (by norm_num)) (imul_px (-215351/312500000) (215351/312500000) pt282.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1379877707/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (355322113/2500000000) := imul_nn (1379877707/10000000000) (355322113/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1044621/1953125) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (43218197/80000000) := imul_nn (1044621/1953125) (43218197/80000000) hp3 hs3 (by norm_num)
  have hS3 : (8007731459/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8049700041/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10419502047/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5258362067/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (868619/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/524288) := imul_nn (868619/524288) (872181/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (425/256) (1781/524288) (by norm_num) hx4
  have hc4 : (-231561197/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-429285477/5000000000) := cos_encl2 _ (425/256) (isub (-231561197/2500000000) (-429285477/5000000000) (imul_py (-446205223/5000000000) (-55775331/625000000) pt283.1 hd4.1 (by norm_num)) (imul_px (-16917171/5000000000) (16917171/5000000000) pt283.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1991402321/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (996313209/1000000000) := sin_encl2 _ (425/256) (iadd (1991402321/2000000000) (996313209/1000000000) (imul_nn (9960043113/10000000000) (4980050291/5000000000) pt283.2 hd4.1 (by norm_num)) (imul_nx (-757877/2500000000) (757877/2500000000) pt283.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-22174383/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-406656843/10000000000) := imul_px (-22174383/500000000) (-406656843/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (943215441/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (596295681/1250000000) := imul_nn (943215441/2000000000) (596295681/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (7785987629/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15692743239/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3783894813/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7643544791/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1008615/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1012761/524288) := imul_nn (1008615/524288) (1012761/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (987/512) (2073/524288) (by norm_num) hx5
  have hc5 : (-3531116371/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-27655957/80000000) := cos_encl2 _ (987/512) (isub (-3531116371/10000000000) (-27655957/80000000) (imul_py (-698813831/2000000000) (-3494041841/10000000000) pt284.1 hd5.1 (by norm_num)) (imul_px (-2315451/625000000) (2315451/625000000) pt284.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4677911127/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9383526133/10000000000) := sin_encl2 _ (987/512) (iadd (4677911127/5000000000) (9383526133/10000000000) (imul_nn (2342409393/2500000000) (1873942163/2000000000) pt284.2 hd5.1 (by norm_num)) (imul_nx (-6907659/5000000000) (6907659/5000000000) pt284.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-46928251/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1451810871/10000000000) := imul_px (-46928251/312500000) (-1451810871/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (392910199/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3990601709/10000000000) := imul_nn (392910199/1000000000) (3990601709/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7035135613/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (890058273/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9532340621/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19277691291/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (561437/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563683/262144) := imul_nn (561437/262144) (563683/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4395/2048) (1123/262144) (by norm_num) hx6
  have hc6 : (-219038791/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2702014381/5000000000) := cos_encl2 _ (4395/2048) (isub (-219038791/400000000) (-2702014381/5000000000) (imul_py (-1360006057/2500000000) (-5439974309/10000000000) pt285.1 hd6.1 (by norm_num)) (imul_px (-35945547/10000000000) (35945547/10000000000) pt285.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (130741483/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8414141003/10000000000) := sin_encl2 _ (4395/2048) (iadd (130741483/156250000) (8414141003/10000000000) (imul_nn (419537973/500000000) (1678167291/2000000000) pt285.2 hd6.1 (by norm_num)) (imul_nx (-5826137/2500000000) (5826137/2500000000) pt285.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2113821803/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2057052157/10000000000) := imul_px (-2113821803/10000000000) (-2057052157/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3185085043/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1624004097/5000000000) := imul_nn (3185085043/10000000000) (1624004097/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (11956449423/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12183880211/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4449953257/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4505139897/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2438957/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2448595/1048576) := imul_nn (2438957/1048576) (2448595/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4773/2048) (4819/1048576) (by norm_num) hx7
  have hc7 : (-69208667/100000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6854156009/10000000000) := cos_encl2 _ (4773/2048) (isub (-69208667/100000000) (-6854156009/10000000000) (imul_py (-6887547723/10000000000) (-3443737493/5000000000) pt286.1 hd7.1 (by norm_num)) (imul_px (-33318977/10000000000) (33318977/10000000000) pt286.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7218213831/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7281597381/10000000000) := sin_encl2 _ (4773/2048) (iadd (7218213831/10000000000) (7281597381/10000000000) (imul_nn (1812466831/2500000000) (453121493/625000000) pt286.2 hd7.1 (by norm_num)) (imul_nx (-31653493/10000000000) (31653493/10000000000) pt286.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1230756981/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1200502613/5000000000) := imul_px (-1230756981/5000000000) (-1200502613/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1264267191/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (647453361/2500000000) := imul_nn (1264267191/5000000000) (647453361/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (9494935461/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1956574997/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24778300667/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25115512929/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2605857/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2616543/1048576) := imul_nn (2605857/1048576) (2616543/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1275/512) (5343/1048576) (by norm_num) hx8
  have hc8 : (-7983502761/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7921615053/10000000000) := cos_encl2 _ (1275/512) (isub (-7983502761/10000000000) (-7921615053/10000000000) (imul_py (-248519079/312500000) (-3976253643/5000000000) pt287.1 hd8.1 (by norm_num)) (imul_px (-30892233/10000000000) (30892233/10000000000) pt287.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3011035209/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6103193891/10000000000) := sin_encl2 _ (1275/512) (iadd (3011035209/5000000000) (6103193891/10000000000) (imul_nn (6062592801/10000000000) (1515667877/2500000000) pt287.2 hd8.1 (by norm_num)) (imul_nx (-40522383/10000000000) (40522383/10000000000) pt287.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-132250443/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-645552557/2500000000) := imul_px (-132250443/500000000) (-645552557/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (392603067/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2022045009/10000000000) := imul_nn (392603067/2000000000) (2022045009/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (6849926601/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7200664757/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13370658001/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13568778969/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2753587/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2764749/1048576) := imul_nn (2753587/1048576) (2764749/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5389/2048) (5581/1048576) (by norm_num) hx9
  have hc9 : (-1750448639/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8700130791/10000000000) := cos_encl2 _ (5389/2048) (isub (-1750448639/2000000000) (-8700130791/10000000000) (imul_py (-4363124397/5000000000) (-1090765649/1250000000) pt288.1 hd9.1 (by norm_num)) (imul_px (-25994401/10000000000) (25994401/10000000000) pt288.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2418698133/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4930355603/10000000000) := sin_encl2 _ (5389/2048) (iadd (2418698133/5000000000) (4930355603/10000000000) (imul_nn (976768269/2000000000) (1220977631/2500000000) pt288.2 hd9.1 (by norm_num)) (imul_nx (-46445079/10000000000) (46445079/10000000000) pt288.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-680954697/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-83172409/312500000) := imul_px (-680954697/2500000000) (-83172409/312500000) hp9 hc9 (by norm_num)
  have hi9 : (295968259/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1534394661/10000000000) := imul_nn (295968259/2000000000) (1534394661/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4126107813/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4539147669/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28221157297/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (28671952599/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (721501/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (724387/262144) := imul_nn (721501/262144) (724387/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (353/128) (1443/262144) (by norm_num) hx10
  have hc10 : (-9293169487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9251807379/10000000000) := cos_encl2 _ (353/128) (isub (-9293169487/10000000000) (-9251807379/10000000000) (imul_py (-370902347/400000000) (-9272418191/10000000000) pt289.1 hd10.1 (by norm_num)) (imul_px (-5152703/2500000000) (5152703/2500000000) pt289.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3693184527/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1897662431/5000000000) := sin_encl2 _ (353/128) (iadd (3693184527/10000000000) (1897662431/5000000000) (imul_nn (374422633/1000000000) (3744283059/10000000000) pt289.2 hd10.1 (by norm_num)) (imul_nx (-51041803/10000000000) (51041803/10000000000) pt289.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1367363689/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-334251911/1250000000) := imul_px (-1367363689/5000000000) (-334251911/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (66714207/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (558430513/5000000000) := imul_nn (66714207/625000000) (558430513/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (278276087/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1865132381/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (29288584609/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (238310509/80000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (375683/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (377213/131072) := imul_nn (375683/131072) (377213/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2941/1024) (765/131072) (by norm_num) hx11
  have hc11 : (-4827261403/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9623276881/10000000000) := cos_encl2 _ (2941/1024) (isub (-4827261403/5000000000) (-9623276881/10000000000) (imul_py (-9638981931/10000000000) (-2409704439/2500000000) pt290.1 hd11.1 (by norm_num)) (imul_px (-124327/80000000) (124327/80000000) pt290.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2606407381/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2718968317/10000000000) := sin_encl2 _ (2941/1024) (iadd (2606407381/10000000000) (2718968317/10000000000) (imul_nn (665666293/2500000000) (1331355263/5000000000) pt290.2 hd11.1 (by norm_num)) (imul_nx (-56257791/10000000000) (56257791/10000000000) pt290.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2700792231/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2642086353/10000000000) := imul_px (-2700792231/10000000000) (-2642086353/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (357796697/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (380307171/5000000000) := imul_nn (357796697/5000000000) (380307171/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-327352949/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-194238493/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30004178003/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (30549427967/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1557261/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1563379/524288) := imul_nn (1557261/524288) (1563379/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6095/2048) (3059/524288) (by norm_num) hx12
  have hc12 : (-9872943957/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-985354953/1000000000) := cos_encl2 _ (6095/2048) (isub (-9872943957/10000000000) (-985354953/1000000000) (imul_py (-9863330687/10000000000) (-24657907/25000000) pt291.1 hd12.1 (by norm_num)) (imul_px (-961327/1000000000) (961327/1000000000) pt291.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1590060593/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1705185413/10000000000) := sin_encl2 _ (6095/2048) (iadd (1590060593/10000000000) (1705185413/10000000000) (imul_nn (82380449/500000000) (823818513/5000000000) pt291.2 hd12.1 (by norm_num)) (imul_nx (-57548387/10000000000) (57548387/10000000000) pt291.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2637131951/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1290673271/5000000000) := imul_px (-2637131951/10000000000) (-1290673271/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (416550137/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (113866719/2500000000) := imul_nn (416550137/10000000000) (113866719/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-3946543747/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1679150257/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1521036407/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (31004894843/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1607265/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1613727/524288) := imul_nn (1607265/524288) (1613727/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6291/2048) (3231/524288) (by norm_num) hx13
  have hc13 : (-1995987597/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1994230121/2000000000) := cos_encl2 _ (6291/2048) (isub (-1995987597/2000000000) (-1994230121/2000000000) (imul_py (-997563901/1000000000) (-498772479/500000000) pt292.1 hd13.1 (by norm_num)) (imul_px (-171959/400000000) (171959/400000000) pt292.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (39756033/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (75906239/1000000000) := sin_encl2 _ (6291/2048) (iadd (39756033/625000000) (75906239/1000000000) (imul_nn (139514567/2000000000) (697586083/10000000000) pt292.2 hd13.1 (by norm_num)) (imul_nx (-61476307/10000000000) (61476307/10000000000) pt292.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2554734271/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2501842221/10000000000) := imul_px (-2554734271/10000000000) (-2501842221/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (39900439/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (12144381/625000000) := imul_nn (39900439/2500000000) (12144381/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-3250639009/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1172028547/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3822541237/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (31199204939/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3307649/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3320703/1048576) := imul_nn (3307649/1048576) (3320703/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6473/2048) (6527/1048576) (by norm_num) hx14
  have hc14 : (-9999371023/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-199936113/200000000) := cos_encl2 _ (6473/2048) (isub (-9999371023/10000000000) (-199936113/200000000) (imul_py (-1999637037/2000000000) (-156218617/156250000) pt293.1 hd14.1 (by norm_num)) (imul_nx (-592919/5000000000) (592919/5000000000) pt293.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-252742279/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-128268533/10000000000) := sin_encl2 _ (6473/2048) (iadd (-252742279/10000000000) (-128268533/10000000000) (imul_py (-47626813/2500000000) (-4762589/250000000) pt293.2 hd14.1 (by norm_num)) (imul_nx (-62235027/10000000000) (62235027/10000000000) pt293.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2460891187/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2410051813/10000000000) := imul_px (-2460891187/10000000000) (-2410051813/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-62201037/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-30923259/10000000000) := imul_px (-62201037/10000000000) (-30923259/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1792433841/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2067548637/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (30518128859/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (389603521/125000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (848473/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (851879/262144) := imul_nn (848473/262144) (851879/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3321/1024) (1703/262144) (by norm_num) hx15
  have hc15 : (-9955047753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9941663471/10000000000) := cos_encl2 _ (3321/1024) (isub (-9955047753/10000000000) (-9941663471/10000000000) (imul_py (-4974230289/5000000000) (-4974125323/5000000000) pt294.1 hd15.1 (by norm_num)) (imul_nx (-263487/400000000) (263487/400000000) pt294.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-215719597/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-949317641/10000000000) := sin_encl2 _ (3321/1024) (iadd (-215719597/2000000000) (-949317641/10000000000) (imul_py (-7921629/78125000) (-506973557/5000000000) pt294.2 hd15.1 (by norm_num)) (imul_nx (-64629473/10000000000) (64629473/10000000000) pt294.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2361811051/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2309256267/10000000000) := imul_px (-2361811051/10000000000) (-2309256267/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-255894769/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-220508139/10000000000) := imul_px (-255894769/10000000000) (-220508139/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-353874383/312500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2115890163/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (3026223409/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (30947773541/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (434387/131072) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (436141/131072) := imul_nn (434387/131072) (436141/131072) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6801/2048) (877/131072) (by norm_num) hx16
  have hc16 : (-9851778229/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4913852283/5000000000) := cos_encl2 _ (6801/2048) (isub (-9851778229/10000000000) (-4913852283/5000000000) (imul_py (-9839851529/10000000000) (-4919815633/5000000000) pt295.1 hd16.1 (by norm_num)) (imul_nx (-119267/100000000) (119267/100000000) pt295.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-462085657/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-858313123/5000000000) := sin_encl2 _ (6801/2048) (iadd (-462085657/2500000000) (-858313123/5000000000) (imul_py (-445626097/2500000000) (-891232243/5000000000) pt295.2 hd16.1 (by norm_num)) (imul_nx (-411489/62500000) (411489/62500000) pt295.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2258531453/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-34448941/156250000) := imul_px (-2258531453/10000000000) (-34448941/156250000) hp16 hc16 (by norm_num)
  have hi16 : (-423734667/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-96276327/2500000000) := imul_px (-423734667/10000000000) (-96276327/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-13582511709/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12784183039/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (29838499423/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (30562668233/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (221923/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (222813/65536) := imul_nn (221923/65536) (222813/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6949/2048) (445/65536) (by norm_num) hx17
  have hc17 : (-9702363643/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9668348223/10000000000) := cos_encl2 _ (6949/2048) (isub (-9702363643/10000000000) (-9668348223/10000000000) (imul_py (-4842733787/5000000000) (-2421311073/2500000000) pt296.1 hd17.1 (by norm_num)) (imul_nx (-16896069/10000000000) (16896069/10000000000) pt296.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-31926027/125000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2422493023/10000000000) := sin_encl2 _ (6949/2048) (iadd (-31926027/125000000) (-2422493023/10000000000) (imul_py (-1244158137/5000000000) (-2488258909/10000000000) pt296.2 hd17.1 (by norm_num)) (imul_nx (-32882943/5000000000) (32882943/5000000000) pt296.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1076891247/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-65601397/312500000) := imul_px (-1076891247/5000000000) (-65601397/312500000) hp17 hc17 (by norm_num)
  have hi17 : (-566968797/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-525984949/10000000000) := imul_px (-566968797/10000000000) (-525984949/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-15736294203/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-14883427743/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (14635765313/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (7509170821/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (1811361/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1818719/524288) := imul_nn (1811361/524288) (1818719/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3545/1024) (3679/524288) (by norm_num) hx18
  have hc18 : (-594589851/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9469013997/10000000000) := cos_encl2 _ (3545/1024) (isub (-594589851/625000000) (-9469013997/10000000000) (imul_py (-4745671323/5000000000) (-9491108967/10000000000) pt297.1 hd18.1 (by norm_num)) (imul_nx (-2209497/1000000000) (2209497/1000000000) pt297.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-321531841/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3082036809/10000000000) := sin_encl2 _ (3545/1024) (iadd (-321531841/1000000000) (-3082036809/10000000000) (imul_py (-3148716371/10000000000) (-24598741/78125000) pt297.2 hd18.1 (by norm_num)) (imul_nx (-66602039/10000000000) (66602039/10000000000) pt297.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-409736107/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-398716381/2000000000) := imul_px (-409736107/2000000000) (-398716381/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (-69240589/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-16222103/250000000) := imul_px (-69240589/1000000000) (-16222103/250000000) hp18 hs18 (by norm_num)
  have hS18 : (-8892487369/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-1054813103/625000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (55818603/19531250) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (7346949791/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (1845183/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1852481/524288) := imul_nn (1845183/524288) (1852481/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3611/1024) (3649/524288) (by norm_num) hx19
  have hc19 : (-1161869363/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9242482301/10000000000) := cos_encl2 _ (3611/1024) (isub (-1161869363/1250000000) (-9242482301/10000000000) (imul_py (-185376617/200000000) (-1853721271/2000000000) pt298.1 hd19.1 (by norm_num)) (imul_nx (-13062027/5000000000) (13062027/5000000000) pt298.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3818011933/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3688900467/10000000000) := sin_encl2 _ (3611/1024) (iadd (-3818011933/10000000000) (-3688900467/10000000000) (imul_py (-469187707/1250000000) (-469176343/1250000000) pt298.2 hd19.1 (by norm_num)) (imul_nx (-64510277/10000000000) (64510277/10000000000) pt298.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1944955769/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1889993057/10000000000) := imul_px (-1944955769/10000000000) (-1889993057/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-399456717/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-754342399/10000000000) := imul_px (-399456717/5000000000) (-754342399/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-19729930507/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-3753400541/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (13890105651/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (5726691353/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (1877389/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1884787/524288) := imul_nn (1877389/524288) (1884787/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1837/512) (3699/524288) (by norm_num) hx20
  have hc20 : (-1810192897/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-561864667/625000000) := cos_encl2 _ (1837/512) (isub (-1810192897/2000000000) (-561864667/625000000) (imul_py (-9020511833/10000000000) (-2255071831/2500000000) pt299.1 hd20.1 (by norm_num)) (imul_nx (-7613163/2500000000) (7613163/2500000000) pt299.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-547491633/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2126270557/5000000000) := sin_encl2 _ (1837/512) (iadd (-547491633/1250000000) (-2126270557/5000000000) (imul_py (-4316290803/10000000000) (-34529467/80000000) pt299.2 hd20.1 (by norm_num)) (imul_nx (-63642261/10000000000) (63642261/10000000000) pt299.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-460747477/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1788195323/10000000000) := imul_px (-460747477/2500000000) (-1788195323/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-891857707/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-845885871/10000000000) := imul_px (-891857707/10000000000) (-845885871/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-4314584083/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-5138799507/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (5377670719/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (13893785447/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3815931/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3831301/1048576) := imul_nn (3815931/1048576) (3831301/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1867/512) (7685/1048576) (by norm_num) hx21
  have hc21 : (-8787719793/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2179145563/2500000000) := cos_encl2 _ (1867/512) (isub (-8787719793/10000000000) (-2179145563/2500000000) (imul_py (-8752268553/10000000000) (-2188008373/2500000000) pt300.1 hd21.1 (by norm_num)) (imul_nx (-886281/250000000) (886281/250000000) pt300.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4901272013/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4772851573/10000000000) := sin_encl2 _ (1867/512) (iadd (-4901272013/10000000000) (-4772851573/10000000000) (imul_py (-4837126749/10000000000) (-4836996837/10000000000) pt300.2 hd21.1 (by norm_num)) (imul_nx (-4009079/625000000) (4009079/625000000) pt300.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1743602689/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-844417191/5000000000) := imul_px (-1743602689/10000000000) (-844417191/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-15194981/156250000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-462369057/5000000000) := imul_px (-15194981/156250000) (-462369057/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-728641347/312500000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2224403241/1000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (25915874811/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1343141639/500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (1937119/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1944865/524288) := imul_nn (1937119/524288) (1944865/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3791/1024) (3873/524288) (by norm_num) hx22
  have hc22 : (-2127217979/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8430092099/10000000000) := cos_encl2 _ (3791/1024) (isub (-2127217979/2500000000) (-8430092099/10000000000) (imul_py (-1693919511/2000000000) (-423468323/500000000) pt301.1 hd22.1 (by norm_num)) (imul_nx (-39274361/10000000000) (39274361/10000000000) pt301.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-107582727/200000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5253858719/10000000000) := sin_encl2 _ (3791/1024) (iadd (-107582727/200000000) (-5253858719/10000000000) (imul_py (-5316570067/10000000000) (-2658212501/5000000000) pt301.2 hd22.1 (by norm_num)) (imul_nx (-62566283/10000000000) (62566283/10000000000) pt301.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-411765749/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-796438487/5000000000) := imul_px (-411765749/2500000000) (-796438487/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-6507749/62500000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-198544701/2000000000) := imul_px (-6507749/62500000) (-198544701/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-249635861/100000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-2979613673/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (24874634971/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (1034804371/400000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3929953/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3945631/1048576) := imul_nn (3929953/1048576) (3945631/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7691/2048) (7839/1048576) (by norm_num) hx23
  have hc23 : (-8217834217/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4065744939/5000000000) := cos_encl2 _ (7691/2048) (isub (-8217834217/10000000000) (-4065744939/5000000000) (imul_py (-8174776267/10000000000) (-2043636957/2500000000) pt302.1 hd23.1 (by norm_num)) (imul_nx (-861159/200000000) (861159/200000000) pt302.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5820716971/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-569832917/1000000000) := sin_encl2 _ (7691/2048) (iadd (-5820716971/10000000000) (-569832917/1000000000) (imul_py (-1151920709/2000000000) (-1439860649/2500000000) pt302.2 hd23.1 (by norm_num)) (imul_nx (-30556713/5000000000) (30556713/5000000000) pt302.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-776801143/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-187509563/1250000000) := imul_px (-776801143/5000000000) (-187509563/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-44016849/400000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-42048529/400000000) := imul_px (-44016849/400000000) (-42048529/400000000) hp23 hs23 (by norm_num)
  have hS23 : (-13258594193/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-791780809/312500000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (11887106873/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (496377921/200000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (1991581/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1999459/524288) := imul_nn (1991581/524288) (1999459/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7795/2048) (3939/524288) (by norm_num) hx24
  have hc24 : (-7918217963/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-782532799/1000000000) := cos_encl2 _ (7795/2048) (isub (-7918217963/10000000000) (-782532799/1000000000) (imul_py (-7871884061/10000000000) (-1967915473/2500000000) pt303.1 hd24.1 (by norm_num)) (imul_nx (-23166951/5000000000) (23166951/5000000000) pt303.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-778283461/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1526952493/2500000000) := sin_encl2 _ (7795/2048) (iadd (-778283461/1250000000) (-1526952493/2500000000) (imul_py (-3083562929/5000000000) (-3083475901/5000000000) pt303.2 hd24.1 (by norm_num)) (imul_nx (-5914183/1000000000) (5914183/1000000000) pt303.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-365873171/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1410853909/10000000000) := imul_px (-365873171/2500000000) (-1410853909/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-575388127/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1101196983/10000000000) := imul_px (-575388127/5000000000) (-1101196983/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-2798068107/1000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-26747839797/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (5655859373/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (23717699067/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (1008549/262144) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (1012571/262144) := imul_nn (1008549/262144) (1012571/262144) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7895/2048) (2011/262144) (by norm_num) hx25
  have hc25 : (-1522338731/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-938883571/1250000000) := cos_encl2 _ (7895/2048) (isub (-1522338731/2000000000) (-938883571/1250000000) (imul_py (-189037309/250000000) (-7561269863/10000000000) pt304.1 hd25.1 (by norm_num)) (imul_nx (-10040259/2000000000) (10040259/2000000000) pt304.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-412624941/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3242896347/5000000000) := sin_encl2 _ (7895/2048) (iadd (-412624941/625000000) (-3242896347/5000000000) (imul_py (-3271996077/5000000000) (-1635949899/2500000000) pt304.2 hd25.1 (by norm_num)) (imul_nx (-29003451/5000000000) (29003451/5000000000) pt304.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-344164511/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1324720633/10000000000) := imul_px (-344164511/2500000000) (-1324720633/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1194043733/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-571946809/5000000000) := imul_px (-1194043733/10000000000) (-571946809/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-14678669557/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-2807256043/1000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (21429393759/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (22573805449/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2971773/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (4083149/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4099635/1048576) := imul_nn (4083149/1048576) (4099635/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7991/2048) (8243/1048576) (by norm_num) hx26
  have hc26 : (-7300721303/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3596076661/5000000000) := cos_encl2 _ (7991/2048) (isub (-7300721303/10000000000) (-3596076661/5000000000) (imul_py (-1811637317/2500000000) (-7246325357/10000000000) pt305.1 hd26.1 (by norm_num)) (imul_nx (-10834407/2000000000) (10834407/2000000000) pt305.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6948085313/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1366788029/2000000000) := sin_encl2 _ (7991/2048) (iadd (-6948085313/10000000000) (-1366788029/2000000000) (imul_py (-6891119193/10000000000) (-1378181253/2000000000) pt305.2 hd26.1 (by norm_num)) (imul_nx (-1424153/250000000) (1424153/250000000) pt305.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-646593763/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-248387379/2000000000) := imul_px (-646593763/5000000000) (-248387379/2000000000) hp26 hc26 (by norm_num)
  have hi26 : (-615362297/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1180080849/10000000000) := imul_px (-615362297/5000000000) (-1180080849/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-383131583/125000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-1172579893/400000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (4039733833/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (106968623/50000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (182049/1048576) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (4130893/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4147123/1048576) := imul_nn (4130893/1048576) (4147123/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2021/512) (8115/1048576) (by norm_num) hx27
  have hc27 : (-139641629/200000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-274809229/400000000) := cos_encl2 _ (2021/512) (isub (-139641629/200000000) (-274809229/400000000) (imul_py (-6926259797/10000000000) (-3463026189/5000000000) pt306.1 hd27.1 (by norm_num)) (imul_nx (-55821653/10000000000) (55821653/10000000000) pt306.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1816643007/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7159150443/10000000000) := sin_encl2 _ (2021/512) (iadd (-1816643007/2500000000) (-7159150443/10000000000) (imul_py (-3606484619/5000000000) (-7212753233/10000000000) pt306.2 hd27.1 (by norm_num)) (imul_nx (-5360279/1000000000) (5360279/1000000000) pt306.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1212197253/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-581227877/5000000000) := imul_px (-1212197253/10000000000) (-581227877/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (-630794607/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-242268301/2000000000) := imul_px (-630794607/5000000000) (-242268301/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (-31862723893/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-30476953079/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (18937079951/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4036476619/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (357131/2097152) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (1044067/262144) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1048221/262144) := imul_nn (1044067/262144) (1048221/262144) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8173/2048) (2077/262144) (by norm_num) hx28
  have hc28 : (-6665844459/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6546678339/10000000000) := cos_encl2 _ (8173/2048) (isub (-6665844459/10000000000) (-6546678339/10000000000) (imul_py (-165159127/250000000) (-3303078859/5000000000) pt307.1 hd28.1 (by norm_num)) (imul_nx (-59479379/10000000000) (59479379/10000000000) pt307.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-7559402439/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1863620169/2500000000) := sin_encl2 _ (8173/2048) (iadd (-7559402439/10000000000) (-1863620169/2500000000) (imul_py (-3753529687/5000000000) (-7506823741/10000000000) pt307.2 hd28.1 (by norm_num)) (imul_nx (-10468613/2000000000) (10468613/2000000000) pt307.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-567574429/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-271551371/2500000000) := imul_px (-567574429/5000000000) (-271551371/2500000000) hp28 hc28 (by norm_num)
  have hi28 : (-1287315823/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-15460317/125000000) := imul_px (-1287315823/10000000000) (-15460317/125000000) hp28 hs28 (by norm_num)
  have hS28 : (-32997872751/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-31563158563/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (551555129/312500000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (3789111547/2000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (350535/2097152) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (4220177/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4237039/1048576) := imul_nn (4220177/1048576) (4237039/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8259/2048) (8431/1048576) (by norm_num) hx29
  have hc29 : (-634793273/1000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3111328131/5000000000) := cos_encl2 _ (8259/2048) (isub (-634793273/1000000000) (-3111328131/5000000000) (imul_py (-3142698041/5000000000) (-628519291/1000000000) pt308.1 hd29.1 (by norm_num)) (imul_nx (-7817081/1250000000) (7817081/1250000000) pt308.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7828313057/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7726987093/10000000000) := sin_encl2 _ (8259/2048) (iadd (-7828313057/10000000000) (-7726987093/10000000000) (imul_py (-7777775781/10000000000) (-7777524369/10000000000) pt308.2 hd29.1 (by norm_num)) (imul_nx (-12634319/2500000000) (12634319/2500000000) pt308.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1061044979/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1013098227/10000000000) := imul_px (-1061044979/10000000000) (-1013098227/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-654243879/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-629007661/5000000000) := imul_px (-654243879/5000000000) (-629007661/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-3405891773/1000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-3257625679/1000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (1634127637/1000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (17687542413/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (167625/1048576) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1377113/8388608) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4262511/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4279697/1048576) := imul_nn (4262511/1048576) (4279697/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4171/1024) (8593/1048576) (by norm_num) hx30
  have hc30 : (-188465049/312500000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2949567769/5000000000) := cos_encl2 _ (4171/1024) (isub (-188465049/312500000) (-2949567769/5000000000) (imul_py (-5965108703/10000000000) (-5964908403/10000000000) pt309.1 hd30.1 (by norm_num)) (imul_nx (-13154573/2000000000) (13154573/2000000000) pt309.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-4037466791/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7976896861/10000000000) := sin_encl2 _ (4171/1024) (iadd (-4037466791/5000000000) (-7976896861/10000000000) (imul_py (-8026049973/10000000000) (-802578047/1000000000) pt309.2 hd30.1 (by norm_num)) (imul_nx (-48883609/10000000000) (48883609/10000000000) pt309.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-990057637/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-188606757/2000000000) := imul_px (-990057637/10000000000) (-188606757/2000000000) hp30 hc30 (by norm_num)
  have hi30 : (-662809373/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-637591999/5000000000) := imul_px (-662809373/5000000000) (-637591999/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-35048975367/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-1340771623/400000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (1876957203/1250000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (3282471683/2000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1317505/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (338333/2097152) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4304077/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4321075/1048576) := imul_nn (4304077/1048576) (4321075/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8423/2048) (8499/1048576) (by norm_num) hx31
  have hc31 : (-1427501061/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-278799521/500000000) := cos_encl2 _ (8423/2048) (isub (-1427501061/2500000000) (-278799521/500000000) (imul_py (-2821545007/5000000000) (-112858093/200000000) pt310.1 hd31.1 (by norm_num)) (imul_nx (-6691423/1000000000) (6691423/1000000000) pt310.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-415068769/500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8209626571/10000000000) := sin_encl2 _ (8423/2048) (iadd (-415068769/500000000) (-8209626571/10000000000) (imul_py (-4127818283/5000000000) (-1651073077/2000000000) pt310.2 hd31.1 (by norm_num)) (imul_nx (-22869407/5000000000) (22869407/5000000000) pt310.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-14393649/156250000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-875758559/10000000000) := imul_px (-14393649/156250000) (-875758559/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-41851837/312500000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-257878877/2000000000) := imul_px (-41851837/312500000) (-257878877/2000000000) hp31 hs31 (by norm_num)
  have hS31 : (-35970168903/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-17197524567/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (341909971/250000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (1512296403/1000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2590297/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2661395/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (2171935/524288) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (2180577/524288) := imul_nn (2171935/524288) (2180577/524288) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8501/2048) (4321/524288) (by norm_num) hx32
  have hc32 : (-5394411741/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-5254707617/10000000000) := cos_encl2 _ (8501/2048) (isub (-5394411741/10000000000) (-5254707617/10000000000) (imul_py (-5324650099/10000000000) (-5324469259/10000000000) pt311.1 hd32.1 (by norm_num)) (imul_nx (-34880821/5000000000) (34880821/5000000000) pt311.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-8508404069/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6736279/8000000) := sin_encl2 _ (8501/2048) (iadd (-8508404069/10000000000) (-6736279/8000000) (imul_py (-2116130037/2500000000) (-8464232671/10000000000) pt311.2 hd32.1 (by norm_num)) (imul_nx (-43883921/10000000000) (43883921/10000000000) pt311.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-427861823/5000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-405646961/5000000000) := imul_px (-427861823/5000000000) (-405646961/5000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1349700931/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-81253067/625000000) := imul_px (-1349700931/10000000000) (-81253067/625000000) hp32 hs32 (by norm_num)
  have hS32 : (-36825892549/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-2200396441/625000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (12326697909/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (6911457479/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (636921/4194304) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1309121/8388608) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (4382199/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4399625/1048576) := imul_nn (4382199/1048576) (4399625/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (67/16) (8713/1048576) (by norm_num) hx33
  have hc33 : (-63538461/125000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-4939088793/10000000000) := cos_encl2 _ (67/16) (isub (-63538461/125000000) (-4939088793/10000000000) (imul_py (-5011169337/10000000000) (-313187271/625000000) pt312.1 hd33.1 (by norm_num)) (imul_nx (-71907543/10000000000) (71907543/10000000000) pt312.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-108692943/125000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-4305928711/5000000000) := sin_encl2 _ (67/16) (iadd (-108692943/125000000) (-4305928711/5000000000) (imul_py (-270431119/312500000) (-4326748527/5000000000) pt312.2 hd33.1 (by norm_num)) (imul_nx (-2602477/625000000) (2602477/625000000) pt312.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-793261849/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-3750097/50000000) := imul_px (-793261849/10000000000) (-3750097/50000000) hp33 hc33 (by norm_num)
  have hi33 : (-678502151/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1307743273/10000000000) := imul_px (-678502151/5000000000) (-1307743273/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-18809577199/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-4494545307/1250000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (10969693607/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (2503034337/2000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2507013/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (1288523/8388608) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (4419387/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4437189/1048576) := imul_nn (4419387/1048576) (4437189/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8649/2048) (8901/1048576) (by norm_num) hx34
  have hc34 : (-2387259711/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-4624493389/10000000000) := cos_encl2 _ (8649/2048) (isub (-2387259711/5000000000) (-4624493389/10000000000) (imul_py (-2349795533/5000000000) (-939884349/2000000000) pt313.1 hd34.1 (by norm_num)) (imul_nx (-18732089/2500000000) (18732089/2500000000) pt313.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-4433387547/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-137291729/156250000) := sin_encl2 _ (8649/2048) (iadd (-4433387547/5000000000) (-137291729/156250000) (imul_py (-4413440943/5000000000) (-1103320483/1250000000) pt313.2 hd34.1 (by norm_num)) (imul_nx (-4986651/1250000000) (4986651/1250000000) pt313.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-733384859/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-345518143/5000000000) := imul_px (-733384859/10000000000) (-345518143/5000000000) hp34 hc34 (by norm_num)
  have hi34 : (-170246417/1250000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1312988851/10000000000) := imul_px (-170246417/1250000000) (-1312988851/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-38352539257/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-18323699371/5000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (9607722271/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (5601091417/5000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2468143/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (39651/262144) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (4456187/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4474117/1048576) := imul_nn (4456187/1048576) (4474117/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8721/2048) (8965/1048576) (by norm_num) hx35
  have hc35 : (-1115815931/2500000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4309437879/10000000000) := cos_encl2 _ (8721/2048) (isub (-1115815931/2500000000) (-4309437879/10000000000) (imul_py (-4386430961/10000000000) (-2193135321/5000000000) pt163.1 hd35.1 (by norm_num)) (imul_nx (-76832763/10000000000) (76832763/10000000000) pt163.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-2256029049/2500000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-2237195623/2500000000) := sin_encl2 _ (8721/2048) (iadd (-2256029049/2500000000) (-2237195623/2500000000) (imul_py (-8986613569/10000000000) (-8986285119/10000000000) pt163.2 hd35.1 (by norm_num)) (imul_nx (-37502627/10000000000) (37502627/10000000000) pt163.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-675097923/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-126794683/2000000000) := imul_px (-675097923/10000000000) (-126794683/2000000000) hp35 hc35 (by norm_num)
  have hi35 : (-272991357/2000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-131648033/1000000000) := imul_px (-272991357/2000000000) (-131648033/1000000000) hp35 hs35 (by norm_num)
  have hS35 : (-1951381859/500000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-37281372157/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (4121382743/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (1235712813/1250000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2430945/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2499969/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (561437/131072) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (563683/131072) := imul_nn (561437/131072) (563683/131072) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4395/1024) (1123/131072) (by norm_num) hx36
  have hc36 : (-207972257/500000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2001429813/5000000000) := cos_encl2 _ (4395/1024) (isub (-207972257/500000000) (-2001429813/5000000000) (imul_py (-2040613641/5000000000) (-1020269371/2500000000) pt314.1 hd36.1 (by norm_num)) (imul_nx (-39108929/5000000000) (39108929/5000000000) pt314.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-9164237901/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-454698423/500000000) := sin_encl2 _ (4395/1024) (iadd (-9164237901/10000000000) (-454698423/500000000) (imul_py (-28528971/31250000) (-9128935641/10000000000) pt314.2 hd36.1 (by norm_num)) (imul_nx (-34967181/10000000000) (34967181/10000000000) pt314.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-30989897/500000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-181249/3125000) := imul_px (-30989897/500000000) (-181249/3125000) hp36 hc36 (by norm_num)
  have hi36 : (-1365560929/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-164709517/1250000000) := imul_px (-1365560929/10000000000) (-164709517/1250000000) hp36 hs36 (by norm_num)
  have hS36 : (-495592939/125000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-37861368957/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (6877204557/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (33468853/39062500) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (299413/2097152) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (615961/4194304) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (4525837/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4543731/1048576) := imul_nn (4525837/1048576) (4543731/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8857/2048) (8947/1048576) (by norm_num) hx37
  have hc37 : (-120607099/312500000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-3701303403/10000000000) := cos_encl2 _ (8857/2048) (isub (-120607099/312500000) (-3701303403/10000000000) (imul_py (-1890217047/5000000000) (-3780296477/10000000000) pt315.1 hd37.1 (by norm_num)) (imul_nx (-39496537/5000000000) (39496537/5000000000) pt315.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-9290135349/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-184505701/200000000) := sin_encl2 _ (8857/2048) (iadd (-9290135349/10000000000) (-184505701/200000000) (imul_py (-9257878703/10000000000) (-144649089/156250000) pt315.2 hd37.1 (by norm_num)) (imul_nx (-16128323/5000000000) (16128323/5000000000) pt315.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-113356429/2000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-528439691/10000000000) := imul_px (-113356429/2000000000) (-528439691/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1364317193/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1317105423/10000000000) := imul_px (-1364317193/10000000000) (-1317105423/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-8042843453/2000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-4798726081/1250000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (1378221841/2500000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (1450184189/2000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (590279/4194304) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2429183/16777216) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (4558985/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4577143/1048576) := imul_nn (4558985/1048576) (4577143/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (4461/1024) (9079/1048576) (by norm_num) hx38
  have hc38 : (-1782953603/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-850865729/2500000000) := cos_encl2 _ (4461/1024) (isub (-1782953603/5000000000) (-850865729/2500000000) (imul_py (-3484750373/10000000000) (-3484619749/10000000000) pt316.1 hd38.1 (by norm_num)) (imul_nx (-81156833/10000000000) (81156833/10000000000) pt316.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-9403353011/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-14948251/16000000) := sin_encl2 _ (4461/1024) (iadd (-9403353011/10000000000) (-14948251/16000000) (imul_py (-1171647577/1250000000) (-937282927/1000000000) pt316.2 hd38.1 (by norm_num)) (imul_nx (-6034479/2000000000) (6034479/2000000000) pt316.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-32269363/625000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-478981181/10000000000) := imul_px (-32269363/625000000) (-478981181/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1361517029/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-657412309/5000000000) := imul_px (-1361517029/10000000000) (-657412309/5000000000) hp38 hs38 (by norm_num)
  have hS38 : (-40730527073/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-38868789829/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (830274067/2000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (5936096327/10000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2328285/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (598973/4194304) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (1147955/262144) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (1152461/262144) := imul_nn (1147955/262144) (1152461/262144) hT hL39 (by norm_num)
  have hd39 := dtrig _ (4493/1024) (2253/262144) (by norm_num) hx39
  have hc39 : (-3271639119/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-3108612559/10000000000) := cos_encl2 _ (4493/1024) (isub (-3271639119/10000000000) (-3108612559/10000000000) (imul_py (-3190184751/10000000000) (-3190066927/10000000000) pt317.1 hd39.1 (by norm_num)) (imul_nx (-2545449/312500000) (2545449/312500000) pt317.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-190098061/200000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-590607303/625000000) := sin_encl2 _ (4493/1024) (iadd (-190098061/200000000) (-590607303/625000000) (imul_py (-1895496993/2000000000) (-9477134933/10000000000) pt317.2 hd39.1 (by norm_num)) (imul_nx (-5483617/2000000000) (5483617/2000000000) pt317.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-9344213/200000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-215701341/5000000000) := imul_px (-9344213/200000000) (-215701341/5000000000) hp39 hc39 (by norm_num)
  have hi39 : (-1357359957/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-655699789/5000000000) := imul_px (-1357359957/10000000000) (-655699789/5000000000) hp39 hs39 (by norm_num)
  have hS39 : (-41197737723/10000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-39300192511/10000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (1397005189/5000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (4624696749/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (2296725/16777216) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2363883/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (4623467/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4641685/1048576) := imul_nn (4623467/1048576) (4641685/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (1131/256) (9109/1048576) (by norm_num) hx40
  have hc40 : (-1492491491/5000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-2818609053/10000000000) := cos_encl2 _ (1131/256) (isub (-1492491491/5000000000) (-2818609053/10000000000) (imul_py (-580370153/2000000000) (-290174127/1000000000) pt318.1 hd40.1 (by norm_num)) (imul_nx (-83132217/10000000000) (83132217/10000000000) pt318.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9594913871/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-2386033979/2500000000) := sin_encl2 _ (1131/256) (iadd (-9594913871/10000000000) (-2386033979/2500000000) (imul_py (-9569705437/10000000000) (-191386887/200000000) pt318.2 hd40.1 (by norm_num)) (imul_nx (-12604217/5000000000) (12604217/5000000000) pt318.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-210289673/5000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-24115927/625000000) := imul_px (-210289673/5000000000) (-24115927/625000000) hp40 hc40 (by norm_num)
  have hi40 : (-54076323/400000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-653274523/5000000000) := imul_px (-54076323/400000000) (-653274523/5000000000) hp40 hs40 (by norm_num)
  have hS40 : (-41618317069/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-39686047343/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (1442102303/10000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (3318147703/10000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (566589/4194304) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (583269/4194304) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (2327251/524288) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (2336557/524288) := imul_nn (2327251/524288) (2336557/524288) hT hL41 (by norm_num)
  have hd41 := dtrig _ (9109/2048) (4653/524288) (by norm_num) hx41
  have hc41 : (-1350615021/5000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1264904111/5000000000) := cos_encl2 _ (9109/2048) (isub (-1350615021/5000000000) (-1264904111/5000000000) (imul_py (-653892659/2500000000) (-653866907/2500000000) pt319.1 hd41.1 (by norm_num)) (imul_nx (-42829703/5000000000) (42829703/5000000000) pt319.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-2418773263/2500000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-9628287119/10000000000) := sin_encl2 _ (9109/2048) (iadd (-2418773263/2500000000) (-9628287119/10000000000) (imul_py (-9651880141/10000000000) (-965150003/1000000000) pt319.2 hd41.1 (by norm_num)) (imul_nx (-23212911/10000000000) (23212911/10000000000) pt319.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-187819451/5000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-170870007/5000000000) := imul_px (-187819451/5000000000) (-170870007/5000000000) hp41 hc41 (by norm_num)
  have hi41 : (-1345439399/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-8129003/62500000) := imul_px (-1345439399/10000000000) (-8129003/62500000) hp41 hs41 (by norm_num)
  have hS41 : (-41993955971/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-40027787357/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (12082863/1250000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (2017507223/10000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (1118553/8388608) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2303399/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (4684705/1048576) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (4703327/1048576) := imul_nn (4684705/1048576) (4703327/1048576) hT hL42 (by norm_num)
  have hd42 := dtrig _ (573/128) (9311/1048576) (by norm_num) hx42
  have hc42 : (-484561113/2000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-56250893/250000000) := cos_encl2 _ (573/128) (isub (-484561113/2000000000) (-56250893/250000000) (imul_py (-23364667/100000000) (-467274917/2000000000) pt320.1 hd42.1 (by norm_num)) (imul_nx (-17267773/2000000000) (17267773/2000000000) pt320.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-389758509/400000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4851042663/5000000000) := sin_encl2 _ (573/128) (iadd (-389758509/400000000) (-4851042663/5000000000) (imul_py (-9723215691/10000000000) (-243070809/250000000) pt320.2 hd42.1 (by norm_num)) (imul_nx (-10373517/5000000000) (10373517/5000000000) pt320.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-332634921/10000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-37503007/1250000000) := imul_px (-332634921/10000000000) (-37503007/1250000000) hp42 hc42 (by norm_num)
  have hi42 : (-267556119/2000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1293694573/10000000000) := imul_px (-267556119/2000000000) (-1293694573/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-10581647723/2500000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-40327811413/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (-1241117691/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (14476253/200000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (2208909/16777216) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (71087/524288) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (2356857/524288) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (2366343/524288) := imul_nn (2356857/524288) (2366343/524288) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9225/2048) (4743/524288) (by norm_num) hx43
  have hc43 : (-269186957/1250000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-1976379667/10000000000) := cos_encl2 _ (9225/2048) (isub (-269186957/1250000000) (-1976379667/10000000000) (imul_py (-258122489/1250000000) (-2064895411/10000000000) pt321.1 hd43.1 (by norm_num)) (imul_nx (-2766117/312500000) (2766117/312500000) pt321.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-9803151199/10000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-2441347227/2500000000) := sin_encl2 _ (9225/2048) (iadd (-9803151199/10000000000) (-2441347227/2500000000) (imul_py (-1956894049/2000000000) (-4892034931/5000000000) pt321.2 hd43.1 (by norm_num)) (imul_nx (-9340477/5000000000) (9340477/5000000000) pt321.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-291987507/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-26021259/1000000000) := imul_px (-291987507/10000000000) (-26021259/1000000000) hp43 hc43 (by norm_num)
  have hi43 : (-166148331/1250000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-160715397/1250000000) := imul_px (-166148331/1250000000) (-160715397/1250000000) hp43 hs43 (by norm_num)
  have hS43 : (-42618578399/10000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-40588024003/10000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (-2570304339/10000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (-280955263/5000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2181703/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2247171/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (1185753/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1190439/262144) := imul_nn (1185753/262144) (1190439/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (4641/1024) (2343/262144) (by norm_num) hx44
  have hc44 : (-939912691/5000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-851945171/5000000000) := cos_encl2 _ (4641/1024) (isub (-939912691/5000000000) (-851945171/5000000000) (imul_py (-1791893649/10000000000) (-71672883/400000000) pt322.1 hd44.1 (by norm_num)) (imul_nx (-87931733/10000000000) (87931733/10000000000) pt322.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-394166467/400000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-982173741/1000000000) := sin_encl2 _ (4641/1024) (iadd (-394166467/400000000) (-982173741/1000000000) (imul_py (-9838146023/10000000000) (-4918876531/5000000000) pt322.2 hd44.1 (by norm_num)) (imul_nx (-4003913/2500000000) (4003913/2500000000) pt322.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-251787251/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-221573273/10000000000) := imul_px (-251787251/10000000000) (-221573273/10000000000) hp44 hc44 (by norm_num)
  have hi44 : (-1319884441/10000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-1277215121/10000000000) := imul_px (-1319884441/10000000000) (-1277215121/10000000000) hp44 hs44 (by norm_num)
  have hS44 : (-857407313/200000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-10202399319/2500000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-194509439/500000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (-1839125647/10000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (2155433/16777216) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (1110251/8388608) := rpow_mid 45 (by norm_num) rp173 rp174 h1 h2
  have hx45 : (4771179/1048576) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (4789909/1048576) := imul_nn (4771179/1048576) (4789909/1048576) hT hL45 (by norm_num)
  have hd45 := dtrig _ (9337/2048) (9365/1048576) (by norm_num) hx45
  have hc45 : (-1615335359/10000000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-719373119/5000000000) := cos_encl2 _ (9337/2048) (isub (-1615335359/10000000000) (-719373119/5000000000) (imul_py (-1527071251/10000000000) (-763505173/5000000000) pt323.1 hd45.1 (by norm_num)) (imul_nx (-22066027/2500000000) (22066027/2500000000) pt323.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-4948176699/5000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-986868221/1000000000) := sin_encl2 _ (9337/2048) (iadd (-4948176699/5000000000) (-986868221/1000000000) (imul_py (-7720871/7812500) (-1235290091/1250000000) pt323.2 hd45.1 (by norm_num)) (imul_nx (-6819259/5000000000) (6819259/5000000000) pt323.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-106896621/5000000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-92420611/5000000000) := imul_px (-106896621/5000000000) (-92420611/5000000000) hp45 hc45 (by norm_num)
  have hi45 : (-1309804471/10000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-253573457/2000000000) := imul_px (-1309804471/10000000000) (-253573457/2000000000) hp45 hs45 (by norm_num)
  have hS45 : (-10771039723/2500000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-20497219249/5000000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-5199993251/10000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (-776748233/2500000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (1065023/8388608) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (1097363/8388608) := rpow_mid 46 (by norm_num) rp176 rp177 h1 h2
  have hx46 : (4798727/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4817657/1048576) := imul_nn (4798727/1048576) (4817657/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (9391/2048) (9465/1048576) (by norm_num) hx46
  have hc46 : (-1355530243/10000000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-36762521/312500000) := cos_encl2 _ (9391/2048) (isub (-1355530243/10000000000) (-36762521/312500000) (imul_py (-632995623/5000000000) (-1265939669/10000000000) pt324.1 hd46.1 (by norm_num)) (imul_nx (-89538997/10000000000) (89538997/10000000000) pt324.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-124137089/125000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-1981541599/2000000000) := sin_encl2 _ (9391/2048) (iadd (-124137089/125000000) (-1981541599/2000000000) (imul_py (-1983907923/2000000000) (-19838271/20000000) pt324.2 hd46.1 (by norm_num)) (imul_nx (-2285501/2000000000) (2285501/2000000000) pt324.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-8866243/500000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-4667393/312500000) := imul_px (-8866243/500000000) (-4667393/312500000) hp46 hc46 (by norm_num)
  have hi46 : (-1299128041/10000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-12578889/100000000) := imul_px (-1299128041/10000000000) (-12578889/100000000) hp46 hs46 (by norm_num)
  have hS46 : (-5407685469/1250000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-20571897537/5000000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-1624780323/2500000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (-545610229/1250000000) := SI_step 45 hI45 hi46 (by norm_num)
  have e1 := imul_nx (18964718041/10000000000) (20278820509/10000000000) hM hS46 (by norm_num)
  have e2 := imul_px (-7798945551/10000000000) (-2608698907/5000000000) hT hI46 (by norm_num)
  have e3 := icmul (-203923589/250000000) (-107350039/156250000) (((46:ℕ)):ℝ) (by positivity) hr46 (by norm_num)
  have hPR : (300882893/1000000000) ≤ PRe 46 σ t ∧ PRe 46 σ t ≤ (8191020199/10000000000) := iadd (300882893/1000000000) (8191020199/10000000000) (iadd (1116577249/1000000000) (3012284539/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-51913780503/10000000000) (-49179692549/10000000000) hT hS46 (by norm_num)
  have f2 := imul_nx (2011937719/10000000000) (1523231553/5000000000) hM hI46 (by norm_num)
  have f3 := icmul (-29879944943/5000000000) (-289314447/50000000) (((46:ℕ)):ℝ) (by positivity) hi46 (by norm_num)
  have hPI : (2902645791/10000000000) ≤ PIm 46 σ t ∧ PIm 46 σ t ≤ (4284129809/5000000000) := isub (2902645791/10000000000) (4284129809/5000000000) (isub (-54960243609/10000000000) (-12797907567/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (300882893/1000000000)^2 ≤ PRe 46 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2902645791/10000000000)^2 ≤ PIm 46 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 46 σ t (17/32) (69/128) (6/5) (1097363/8388608) (300882893/1000000000) (2902645791/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp46.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (381/320) ≤ t) (h4 : t ≤ (153/128)) : ZC σ t := by
  refine ⟨30, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (381/320) ≤ t ∧ t ≤ (153/128) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp181 rp182 h1 h2
  have hx2 : (864857/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (868775/1048576) := imul_nn (864857/1048576) (868775/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1693/2048) (1959/1048576) (by norm_num) hx2
  have hc2 : (6759609647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6787109873/10000000000) := cos_encl2 _ (1693/2048) (isub (6759609647/10000000000) (6787109873/10000000000) (imul_nn (6773353849/10000000000) (6773365671/10000000000) pt237.1 hd2.1 (by norm_num)) (imul_px (-6872101/5000000000) (6872101/5000000000) pt237.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3672032817/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (921173391/1250000000) := sin_encl2 _ (1693/2048) (iadd (3672032817/5000000000) (921173391/1250000000) (imul_nn (7356719961/10000000000) (7356732801/10000000000) pt237.2 hd2.1 (by norm_num)) (imul_px (-12654327/10000000000) (12654327/10000000000) pt237.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4626959913/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (583876497/1250000000) := imul_nn (4626959913/10000000000) (583876497/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (5027020651/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5071745731/10000000000) := imul_nn (5027020651/10000000000) (5071745731/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14626959913/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1833876497/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5027020651/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5071745731/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp183 rp184 h1 h2
  have hx3 : (1371441/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1376975/1048576) := imul_nn (1371441/1048576) (1376975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (671/512) (2767/1048576) (by norm_num) hx3
  have hc3 : (2547707587/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1299357843/5000000000) := cos_encl2 _ (671/512) (isub (2547707587/10000000000) (1299357843/5000000000) (imul_nn (643301789/2500000000) (2573216117/10000000000) pt238.1 hd3.1 (by norm_num)) (imul_px (-25499569/10000000000) (25499569/10000000000) pt238.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1207054287/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2417512109/2500000000) := sin_encl2 _ (671/512) (iadd (1207054287/1250000000) (2417512109/2500000000) (imul_nn (9663224543/10000000000) (9663258189/10000000000) pt238.2 hd3.1 (by norm_num)) (imul_px (-6790247/10000000000) (6790247/10000000000) pt238.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1397088089/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1437343889/10000000000) := imul_nn (1397088089/10000000000) (1437343889/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5295305241/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5348482367/10000000000) := imul_nn (5295305241/10000000000) (5348482367/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8012024001/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3221671173/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2580581473/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5210114049/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp185 rp186 h1 h2
  have hx4 : (865367/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (868777/524288) := imul_nn (865367/524288) (868777/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3387/2048) (1705/524288) (by norm_num) hx4
  have hc4 : (-215394477/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-398378451/5000000000) := cos_encl2 _ (3387/2048) (isub (-215394477/2500000000) (-398378451/5000000000) (imul_py (-414584799/5000000000) (-207291303/2500000000) pt239.1 hd4.1 (by norm_num)) (imul_px (-3240831/1000000000) (3240831/1000000000) pt239.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4981407709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2492065271/2500000000) := sin_encl2 _ (3387/2048) (iadd (4981407709/5000000000) (2492065271/2500000000) (imul_nn (4982755951/5000000000) (49827823/50000000) pt239.2 hd4.1 (by norm_num)) (imul_nx (-674121/2500000000) (674121/2500000000) pt239.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-204040663/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-186656933/5000000000) := imul_px (-204040663/5000000000) (-186656933/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1166998721/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4721408423/10000000000) := imul_nn (1166998721/2500000000) (4721408423/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3903991669/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15735041999/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1873790097/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15141636521/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp187 rp188 h1 h2
  have hx5 : (2009137/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2017231/1048576) := imul_nn (2009137/1048576) (2017231/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (983/512) (4047/1048576) (by norm_num) hx5
  have hc5 : (-3457029241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-423058761/1250000000) := cos_encl2 _ (983/512) (isub (-3457029241/10000000000) (-423058761/1250000000) (imul_py (-855190601/2500000000) (-136829477/400000000) pt240.1 hd5.1 (by norm_num)) (imul_px (-36266837/10000000000) (36266837/10000000000) pt240.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2345862381/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4704962257/5000000000) := sin_encl2 _ (983/512) (iadd (2345862381/2500000000) (4704962257/5000000000) (imul_nn (375866081/400000000) (9396722013/10000000000) pt240.2 hd5.1 (by norm_num)) (imul_nx (-13202501/10000000000) (13202501/10000000000) pt240.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-36295661/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1403593309/10000000000) := imul_px (-36295661/250000000) (-1403593309/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (60804141/156250000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3951825759/10000000000) := imul_nn (60804141/156250000) (3951825759/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3541035059/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1433144869/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (94408929/50000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (477336557/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp189 rp190 h1 h2
  have hx6 : (2236941/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2246131/1048576) := imul_nn (2236941/1048576) (2246131/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2189/1024) (4595/1048576) (by norm_num) hx6
  have hc6 : (-1351788373/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1333292293/2500000000) := cos_encl2 _ (2189/1024) (isub (-1351788373/2500000000) (-1333292293/2500000000) (imul_py (-2685093557/5000000000) (-107402711/200000000) pt241.1 hd6.1 (by norm_num)) (imul_px (-18483189/5000000000) (18483189/5000000000) pt241.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4206044719/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8459236189/10000000000) := sin_encl2 _ (2189/1024) (iadd (4206044719/5000000000) (8459236189/10000000000) (imul_nn (1687124463/2000000000) (527231457/625000000) pt241.2 hd6.1 (by norm_num)) (imul_nx (-23532877/10000000000) (23532877/10000000000) pt241.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2058243203/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1000930017/5000000000) := imul_px (-2058243203/10000000000) (-1000930017/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3157564499/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1610012127/5000000000) := imul_nn (3157564499/10000000000) (1610012127/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (12105897033/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (770599291/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22039350299/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11156743267/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp191 rp192 h1 h2
  have hx7 : (1214569/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1219479/524288) := imul_nn (1214569/524288) (1219479/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2377/1024) (2455/524288) (by norm_num) hx7
  have hc7 : (-1370847593/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1357134279/2000000000) := cos_encl2 _ (2377/1024) (isub (-1370847593/2000000000) (-1357134279/2000000000) (imul_py (-1363998413/2000000000) (-1363983459/2000000000) pt242.1 hd7.1 (by norm_num)) (imul_px (-342459/100000000) (342459/100000000) pt242.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1820378513/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (459091501/625000000) := sin_encl2 _ (2377/1024) (iadd (1820378513/2500000000) (459091501/625000000) (imul_nn (457090559/625000000) (1828382281/2500000000) pt242.2 hd7.1 (by norm_num)) (imul_nx (-7983723/2500000000) (7983723/2500000000) pt242.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2401035979/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2341152277/10000000000) := imul_px (-2401035979/10000000000) (-2341152277/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2512224983/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (160819513/625000000) := imul_nn (2512224983/10000000000) (160819513/625000000) hp7 hs7 (by norm_num)
  have hS7 : (4852430527/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9988436379/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12275787641/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12443299371/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp193 rp194 h1 h2
  have hx8 : (2595597/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2606323/1048576) := imul_nn (2595597/1048576) (2606323/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (635/256) (5363/1048576) (by norm_num) hx8
  have hc8 : (-7924430077/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-982689957/1250000000) := cos_encl2 _ (635/256) (isub (-7924430077/10000000000) (-982689957/1250000000) (imul_py (-1578605297/2000000000) (-493307703/625000000) pt243.1 hd8.1 (by norm_num)) (imul_px (-3925449/1250000000) (3925449/1250000000) pt243.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6099593767/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3090206359/5000000000) := sin_encl2 _ (635/256) (iadd (6099593767/10000000000) (3090206359/5000000000) (imul_nn (383747693/625000000) (6140043397/10000000000) pt243.2 hd8.1 (by norm_num)) (imul_nx (-40369321/10000000000) (40369321/10000000000) pt243.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-645782551/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2521325631/10000000000) := imul_px (-645782551/2500000000) (-2521325631/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (391249091/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (402926409/2000000000) := imul_nn (391249091/2000000000) (402926409/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (142434617/200000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1866777687/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26507820737/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (26901230787/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp195 rp196 h1 h2
  have hx9 : (2742883/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2753949/1048576) := imul_nn (2742883/1048576) (2753949/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (671/256) (5533/1048576) (by norm_num) hx9
  have hc9 : (-8701953383/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1729869873/2000000000) := cos_encl2 _ (671/256) (isub (-8701953383/10000000000) (-1729869873/2000000000) (imul_py (-1735142353/2000000000) (-8675590983/10000000000) pt244.1 hd9.1 (by norm_num)) (imul_px (-13120809/5000000000) (13120809/5000000000) pt244.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (98545643/200000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (313681831/625000000) := sin_encl2 _ (671/256) (iadd (98545643/200000000) (313681831/625000000) (imul_nn (994612221/2000000000) (4973130341/10000000000) pt244.2 hd9.1 (by norm_num)) (imul_nx (-9155791/2000000000) (9155791/2000000000) pt244.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-665519311/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1300474567/5000000000) := imul_px (-665519311/2500000000) (-1300474567/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (185210611/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1535370697/10000000000) := imul_nn (185210611/1250000000) (1535370697/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2229826803/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2433080807/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (44783209/16000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7109150371/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp197 rp198 h1 h2
  have hx10 : (2874687/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2886337/1048576) := imul_nn (2874687/1048576) (2886337/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2813/1024) (5825/1048576) (by norm_num) hx10
  have hc10 : (-2313288713/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-368412321/400000000) := cos_encl2 _ (2813/1024) (isub (-2313288713/2500000000) (-368412321/400000000) (imul_py (-4615901331/5000000000) (-1846332043/2000000000) pt245.1 hd10.1 (by norm_num)) (imul_px (-2135219/1000000000) (2135219/1000000000) pt245.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3792329289/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (15579827/40000000) := sin_encl2 _ (2813/1024) (iadd (3792329289/10000000000) (15579827/40000000) (imul_nn (768722673/2000000000) (1921836337/5000000000) pt245.2 hd10.1 (by norm_num)) (imul_nx (-12821019/2500000000) (12821019/2500000000) pt245.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1337203751/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2614561811/10000000000) := imul_px (-1337203751/5000000000) (-2614561811/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (269135389/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (225149189/2000000000) := imul_nn (269135389/2500000000) (225149189/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (223155763/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2251599803/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (29066047181/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (29562347429/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp199 rp200 h1 h2
  have hx11 : (1496839/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1502969/524288) := imul_nn (1496839/524288) (1502969/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5859/2048) (3065/524288) (by norm_num) hx11
  have hc11 : (-1203083667/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9592108929/10000000000) := cos_encl2 _ (5859/2048) (isub (-1203083667/1250000000) (-9592108929/10000000000) (imul_py (-2402117807/2500000000) (-9608307037/10000000000) pt246.1 hd11.1 (by norm_num)) (imul_px (-4049527/2500000000) (4049527/2500000000) pt246.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2714571923/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (706740493/2500000000) := sin_encl2 _ (5859/2048) (iadd (2714571923/10000000000) (706740493/2500000000) (imul_nn (2770743273/10000000000) (1385395311/5000000000) pt246.2 hd11.1 (by norm_num)) (imul_nx (-1123427/200000000) (1123427/200000000) pt246.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2642471523/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-646163181/2500000000) := imul_px (-2642471523/10000000000) (-646163181/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (365729047/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (38807393/500000000) := imul_nn (365729047/5000000000) (38807393/500000000) hp11 hs11 (by norm_num)
  have hS11 : (-857225419/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-333052921/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1191900211/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (30338495289/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp201 rp202 h1 h2
  have hx12 : (3102181/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3114523/1048576) := imul_nn (3102181/1048576) (3114523/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6071/2048) (6171/1048576) (by norm_num) hx12
  have hc12 : (-4926860867/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4916399531/5000000000) := cos_encl2 _ (6071/2048) (isub (-4926860867/5000000000) (-4916399531/5000000000) (imul_py (-9843345629/10000000000) (-9843175167/10000000000) pt247.1 hd12.1 (by norm_num)) (imul_px (-2075221/2000000000) (2075221/2000000000) pt247.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (426286827/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (910518233/5000000000) := sin_encl2 _ (6071/2048) (iadd (426286827/2500000000) (910518233/5000000000) (imul_nn (88153831/500000000) (881553577/5000000000) pt247.2 hd12.1 (by norm_num)) (imul_nx (-1810291/312500000) (1810291/312500000) pt247.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-80668581/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1263192771/5000000000) := imul_px (-80668581/312500000) (-1263192771/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (438111211/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (119264929/2500000000) := imul_nn (438111211/10000000000) (119264929/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-3438620011/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2859438463/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (15117808243/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6163111001/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp203 rp204 h1 h2
  have hx13 : (1601119/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1607585/524288) := imul_nn (1601119/524288) (1607585/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6267/2048) (3233/524288) (by norm_num) hx13
  have hc13 : (-9971801591/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1992313541/2000000000) := cos_encl2 _ (6267/2048) (isub (-9971801591/10000000000) (-1992313541/2000000000) (imul_py (-2491694849/2500000000) (-99665899/100000000) pt248.1 hd13.1 (by norm_num)) (imul_px (-1004439/2000000000) (1004439/2000000000) pt248.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (150592463/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (875897257/10000000000) := sin_encl2 _ (6267/2048) (iadd (150592463/2000000000) (875897257/10000000000) (imul_nn (814422043/10000000000) (814437529/10000000000) pt248.2 hd13.1 (by norm_num)) (imul_nx (-3841233/625000000) (3841233/625000000) pt248.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2502008531/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-956973/3906250) := imul_px (-2502008531/10000000000) (-956973/3906250) hp13 hc13 (by norm_num)
  have hi13 : (185176213/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (109884979/5000000000) := imul_nn (185176213/10000000000) (109884979/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2970314271/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5309289343/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (30420792699/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (31035324963/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp205 rp206 h1 h2
  have hx14 : (3294759/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3307993/1048576) := imul_nn (3294759/1048576) (3307993/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (403/128) (6617/1048576) (by norm_num) hx14
  have hc14 : (-10000197681/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249891837/1250000000) := cos_encl2 _ (403/128) (isub (-10000197681/10000000000) (-1249891837/1250000000) (imul_py (-4999882871/5000000000) (-1999913327/2000000000) pt249.1 hd14.1 (by norm_num)) (imul_nx (-431939/10000000000) (431939/10000000000) pt249.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-65775541/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2671707/5000000000) := sin_encl2 _ (403/128) (iadd (-65775541/5000000000) (-2671707/5000000000) (imul_py (-6844793/1000000000) (-34223283/5000000000) pt249.2 hd14.1 (by norm_num)) (imul_nx (-3943947/625000000) (3943947/625000000) pt249.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2410872553/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-590355121/2500000000) := imul_px (-2410872553/10000000000) (-590355121/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-31714663/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1261913/10000000000) := imul_px (-31714663/10000000000) (-1261913/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1670300219/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7670709827/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (7597269509/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (620681261/200000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp207 rp208 h1 h2
  have hx15 : (1690289/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1697103/524288) := imul_nn (1690289/524288) (1697103/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (827/256) (3407/524288) (by norm_num) hx15
  have hc15 : (-622893691/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-995455301/1000000000) := cos_encl2 _ (827/256) (isub (-622893691/625000000) (-995455301/1000000000) (imul_py (-2490132797/2500000000) (-4980160439/5000000000) pt250.1 hd15.1 (by norm_num)) (imul_nx (-1441967/2500000000) (1441967/2500000000) pt250.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-476159133/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3291383/40000000) := sin_encl2 _ (827/256) (iadd (-476159133/5000000000) (-3291383/40000000) (imul_py (-887591379/10000000000) (-887572637/10000000000) pt250.2 hd15.1 (by norm_num)) (imul_nx (-64726887/10000000000) (64726887/10000000000) pt250.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2314981609/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-226384459/1000000000) := imul_px (-2314981609/10000000000) (-226384459/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-221205411/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-187129939/10000000000) := imul_px (-221205411/10000000000) (-187129939/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-666655169/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9934554417/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (241342981/80000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (30846933111/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp209 rp210 h1 h2
  have hx16 : (865367/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (868777/262144) := imul_nn (865367/262144) (868777/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3387/1024) (1705/262144) (by norm_num) hx16
  have hc16 : (-197464887/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1970307631/2000000000) := cos_encl2 _ (3387/1024) (isub (-197464887/200000000) (-1970307631/2000000000) (imul_py (-2465623889/2500000000) (-9862286949/10000000000) pt251.1 hd16.1 (by norm_num)) (imul_nx (-5374397/5000000000) (5374397/5000000000) pt251.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1716774889/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-397111857/2500000000) := sin_encl2 _ (3387/1024) (iadd (-1716774889/10000000000) (-397111857/2500000000) (imul_py (-1652628637/10000000000) (-20657421/125000000) pt251.2 hd16.1 (by norm_num)) (imul_nx (-16036563/2500000000) (16036563/2500000000) pt251.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2214951493/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1081360771/5000000000) := imul_px (-2214951493/10000000000) (-1081360771/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-385139167/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-348714019/10000000000) := imul_px (-385139167/10000000000) (-348714019/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-12881434197/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12097275959/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (14891366729/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (7624554773/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp211 rp212 h1 h2
  have hx17 : (1768523/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1775541/524288) := imul_nn (1768523/524288) (1775541/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3461/1024) (3509/524288) (by norm_num) hx17
  have hc17 : (-9733227871/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9701414253/10000000000) := cos_encl2 _ (3461/1024) (isub (-9733227871/10000000000) (-9701414253/10000000000) (imul_py (-1943485977/2000000000) (-9717212239/10000000000) pt252.1 hd17.1 (by norm_num)) (imul_nx (-7898993/5000000000) (7898993/5000000000) pt252.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-606363029/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2295323939/10000000000) := sin_encl2 _ (3461/1024) (iadd (-606363029/2500000000) (-2295323939/10000000000) (imul_py (-1180207231/5000000000) (-2360361593/10000000000) pt252.2 hd17.1 (by norm_num)) (imul_nx (-32518827/5000000000) (32518827/5000000000) pt252.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-211333463/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-412062453/2000000000) := imul_px (-211333463/1000000000) (-412062453/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (-526628167/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-487463367/10000000000) := imul_px (-526628167/10000000000) (-487463367/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-14994768827/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-55303079/39062500) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (29256105291/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1200430229/400000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp213 rp214 h1 h2
  have hx18 : (3608515/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3622973/1048576) := imul_nn (3608515/1048576) (3622973/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3531/1024) (7229/1048576) (by norm_num) hx18
  have hc18 : (-1910862821/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2378116391/2500000000) := cos_encl2 _ (3531/1024) (isub (-1910862821/2000000000) (-2378116391/2500000000) (imul_py (-4766751557/5000000000) (-1906655311/2000000000) pt253.1 hd18.1 (by norm_num)) (imul_nx (-20810991/10000000000) (20810991/10000000000) pt253.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-771096681/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-738216229/2500000000) := sin_encl2 _ (3531/1024) (iadd (-771096681/2500000000) (-738216229/2500000000) (imul_py (-3018661689/10000000000) (-3018589951/10000000000) pt253.2 hd18.1 (by norm_num)) (imul_nx (-13145007/2000000000) (13145007/2000000000) pt253.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-100577181/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1958013513/10000000000) := imul_px (-100577181/500000000) (-1958013513/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-129875957/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-607807657/10000000000) := imul_px (-129875957/2000000000) (-607807657/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-17006312447/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16115601737/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (14303362753/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (7350737017/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp215 rp216 h1 h2
  have hx19 : (229751/65536) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (230665/65536) := imul_nn (229751/65536) (230665/65536) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3597/1024) (457/65536) (by norm_num) hx19
  have hc19 : (-4672284243/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9293765741/10000000000) := cos_encl2 _ (3597/1024) (isub (-4672284243/5000000000) (-9293765741/10000000000) (imul_py (-1863856081/2000000000) (-4659526911/5000000000) pt254.1 hd19.1 (by norm_num)) (imul_nx (-25288081/10000000000) (25288081/10000000000) pt254.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3691418337/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3561358511/10000000000) := sin_encl2 _ (3597/1024) (iadd (-3691418337/10000000000) (-3561358511/10000000000) (imul_py (-362643251/1000000000) (-1813172169/5000000000) pt254.2 hd19.1 (by norm_num)) (imul_nx (-64985827/10000000000) (64985827/10000000000) pt254.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1910871423/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-371452249/2000000000) := imul_px (-1910871423/10000000000) (-371452249/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-377429189/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-711700007/10000000000) := imul_px (-377429189/5000000000) (-711700007/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1891718387/1000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-8986431491/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3481483391/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (28691248061/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp217 rp218 h1 h2
  have hx20 : (3739877/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3754779/1048576) := imul_nn (3739877/1048576) (3754779/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7319/2048) (7451/1048576) (by norm_num) hx20
  have hc20 : (-9110484939/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1131341927/1250000000) := cos_encl2 _ (7319/2048) (isub (-9110484939/10000000000) (-1131341927/1250000000) (imul_py (-4540362403/5000000000) (-9080495549/10000000000) pt255.1 hd20.1 (by norm_num)) (imul_nx (-29760133/10000000000) (29760133/10000000000) pt255.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-850531311/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1030874673/2500000000) := sin_encl2 _ (7319/2048) (iadd (-850531311/2000000000) (-1030874673/2500000000) (imul_py (-1047032623/2500000000) (-837604951/2000000000) pt255.2 hd20.1 (by norm_num)) (imul_nx (-64526063/10000000000) (64526063/10000000000) pt255.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-36243939/200000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1758663589/10000000000) := imul_px (-36243939/200000000) (-1758663589/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-422955051/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-801243951/10000000000) := imul_px (-422955051/5000000000) (-801243951/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1036469041/500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-19731526571/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (13502978513/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2789000411/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp219 rp220 h1 h2
  have hx21 : (950145/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (953983/262144) := imul_nn (950145/262144) (953983/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3719/1024) (1919/262144) (by norm_num) hx21
  have hc21 : (-4428325399/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4393739777/5000000000) := cos_encl2 _ (3719/1024) (isub (-4428325399/5000000000) (-4393739777/5000000000) (imul_py (-1102772921/1250000000) (-1102743373/1250000000) pt256.1 hd21.1 (by norm_num)) (imul_nx (-3446743/1000000000) (3446743/1000000000) pt256.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-37288963/78125000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4643697211/10000000000) := sin_encl2 _ (3719/1024) (iadd (-37288963/78125000) (-4643697211/10000000000) (imul_py (-4708405317/10000000000) (-2354139579/5000000000) pt256.2 hd21.1 (by norm_num)) (imul_nx (-64581947/10000000000) (64581947/10000000000) pt256.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-107248453/625000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-207819029/1250000000) := imul_px (-107248453/625000000) (-207819029/1250000000) hp21 hc21 (by norm_num)
  have hi21 : (-231191457/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-219641739/2500000000) := imul_px (-231191457/2500000000) (-219641739/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-5611339017/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-21394078803/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (13040595599/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (13505718577/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp221 rp222 h1 h2
  have hx22 : (3859009/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3874239/1048576) := imul_nn (3859009/1048576) (3874239/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (59/16) (7615/1048576) (by norm_num) hx22
  have hc22 : (-8584270587/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8508635121/10000000000) := cos_encl2 _ (59/16) (isub (-8584270587/10000000000) (-8508635121/10000000000) (imul_py (-8546565541/10000000000) (-8546340167/10000000000) pt257.1 hd22.1 (by norm_num)) (imul_nx (-18852523/5000000000) (18852523/5000000000) pt257.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-5254004861/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-51297337/100000000) := sin_encl2 _ (59/16) (iadd (-5254004861/10000000000) (-51297337/100000000) (imul_py (-5191937737/10000000000) (-648975103/1250000000) pt257.2 hd22.1 (by norm_num)) (imul_nx (-15516781/2500000000) (15516781/2500000000) pt257.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-811005881/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1569358669/10000000000) := imul_px (-811005881/5000000000) (-1569358669/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-496376343/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-946143763/10000000000) := imul_px (-496376343/5000000000) (-946143763/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-2406736783/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-717607421/312500000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (1568027407/625000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (26065293391/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp223 rp224 h1 h2
  have hx23 : (3914541/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3930323/1048576) := imul_nn (3914541/1048576) (3930323/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7661/2048) (7891/1048576) (by norm_num) hx23
  have hc23 : (-4150351601/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4107796877/5000000000) := cos_encl2 _ (7661/2048) (isub (-4150351601/5000000000) (-4107796877/5000000000) (imul_py (-41291327/50000000) (-2064507889/2500000000) pt258.1 hd23.1 (by norm_num)) (imul_nx (-21218901/5000000000) (21218901/5000000000) pt258.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1425347329/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5576935403/10000000000) := sin_encl2 _ (7661/2048) (iadd (-1425347329/2500000000) (-5576935403/10000000000) (imul_py (-5639242201/10000000000) (-2819541259/5000000000) pt258.2 hd23.1 (by norm_num)) (imul_nx (-12429423/2000000000) (12429423/2000000000) pt258.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1531295021/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-92432289/625000000) := imul_px (-1531295021/10000000000) (-92432289/625000000) hp23 hc23 (by norm_num)
  have hi23 : (-1051779453/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-125490359/1250000000) := imul_px (-1051779453/10000000000) (-125490359/1250000000) hp23 hs23 (by norm_num)
  have hS23 : (-25598662851/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-1527647131/625000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (24036659059/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (25061370519/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (378103/2097152) := rpow_mid 24 (by norm_num) rp225 rp226 h1 h2
  have hx24 : (3967675/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3983685/1048576) := imul_nn (3967675/1048576) (3983685/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7765/2048) (8005/1048576) (by norm_num) hx24
  have hc24 : (-2001892641/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-24734211/31250000) := cos_encl2 _ (7765/2048) (isub (-2001892641/2500000000) (-24734211/31250000) (imul_py (-7961375041/10000000000) (-7961143043/10000000000) pt259.1 hd24.1 (by norm_num)) (imul_nx (-46195523/10000000000) (46195523/10000000000) pt259.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-1222387193/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5990202763/10000000000) := sin_encl2 _ (7765/2048) (iadd (-1222387193/2000000000) (-5990202763/10000000000) (imul_py (-6051157531/10000000000) (-6050981197/10000000000) pt259.2 hd24.1 (by norm_num)) (imul_nx (-30389217/5000000000) (30389217/5000000000) pt259.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-288742681/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1392017399/10000000000) := imul_px (-288742681/2000000000) (-1392017399/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-550971347/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-842807/8000000) := imul_px (-550971347/5000000000) (-842807/8000000) hp24 hs24 (by norm_num)
  have hS24 : (-422537129/156250000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-5166874299/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (4586943273/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (24007861769/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (721375/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (739747/4194304) := rpow_mid 25 (by norm_num) rp227 rp228 h1 h2
  have hx25 : (2009137/524288) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (2017231/524288) := imul_nn (2009137/524288) (2017231/524288) hT hL25 (by norm_num)
  have hd25 := dtrig _ (983/256) (4047/524288) (by norm_num) hx25
  have hc25 : (-7709301009/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1902456157/2500000000) := cos_encl2 _ (983/256) (isub (-7709301009/10000000000) (-1902456157/2500000000) (imul_py (-7659676917/10000000000) (-95743109/125000000) pt260.1 hd25.1 (by norm_num)) (imul_nx (-12406023/2500000000) (12406023/2500000000) pt260.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6487916027/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1592368449/2500000000) := sin_encl2 _ (983/256) (iadd (-6487916027/10000000000) (-1592368449/2500000000) (imul_py (-257151627/400000000) (-1607149787/2500000000) pt260.2 hd25.1 (by norm_num)) (imul_nx (-7390669/1250000000) (7390669/1250000000) pt260.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-271937003/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-327201917/2500000000) := imul_px (-271937003/2000000000) (-327201917/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (-1144270043/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-547740359/5000000000) := imul_px (-1144270043/10000000000) (-547740359/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-28402061271/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-27143179163/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (10895223161/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (22912381051/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (706067/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2897085/16777216) := rpow_mid 26 (by norm_num) rp229 rp230 h1 h2
  have hx26 : (4067419/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4083621/1048576) := imul_nn (4067419/1048576) (4083621/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (995/256) (8101/1048576) (by norm_num) hx26
  have hc26 : (-7402409403/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3648709691/5000000000) := cos_encl2 _ (995/256) (isub (-7402409403/10000000000) (-3648709691/5000000000) (imul_py (-1837506017/2500000000) (-7349804717/10000000000) pt261.1 hd26.1 (by norm_num)) (imul_nx (-10477067/2000000000) (10477067/2000000000) pt261.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6837429167/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-420228651/625000000) := sin_encl2 _ (995/256) (iadd (-6837429167/10000000000) (-420228651/625000000) (imul_py (-6780644971/10000000000) (-1695110653/2500000000) pt261.2 hd26.1 (by norm_num)) (imul_nx (-14196049/2500000000) (14196049/2500000000) pt261.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1278246001/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1228443863/10000000000) := imul_px (-1278246001/10000000000) (-1228443863/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-118068537/1000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-565928617/5000000000) := imul_px (-118068537/1000000000) (-565928617/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (-3710038409/1250000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-14185811513/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (2576220119/1250000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (21780523817/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2766575/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2838741/16777216) := rpow_mid 27 (by norm_num) rp231 rp232 h1 h2
  have hx27 : (4114325/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4130923/1048576) := imul_nn (4114325/1048576) (4130923/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2013/512) (8299/1048576) (by norm_num) hx27
  have hc27 : (-7094336271/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3490834029/5000000000) := cos_encl2 _ (2013/512) (isub (-7094336271/10000000000) (-3490834029/5000000000) (imul_py (-3519056191/5000000000) (-7037891947/10000000000) pt262.1 hd27.1 (by norm_num)) (imul_nx (-56223889/10000000000) (56223889/10000000000) pt262.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3579786903/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7047944421/10000000000) := sin_encl2 _ (2013/512) (iadd (-3579786903/5000000000) (-7047944421/10000000000) (imul_py (-7103870361/10000000000) (-3551823933/5000000000) pt262.2 hd27.1 (by norm_num)) (imul_nx (-11140689/2000000000) (11140689/2000000000) pt262.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1200376943/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-115128209/1000000000) := imul_px (-1200376943/10000000000) (-115128209/1000000000) hp27 hc27 (by norm_num)
  have hi27 : (-605707637/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-116221111/1000000000) := imul_px (-605707637/5000000000) (-116221111/1000000000) hp27 hs27 (by norm_num)
  have hS27 : (-6176136843/2000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-7380726279/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (9699172839/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (20618312707/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2712095/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2783631/16777216) := rpow_mid 28 (by norm_num) rp233 rp234 h1 h2
  have hx28 : (2079939/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2088253/524288) := imul_nn (2079939/524288) (2088253/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8141/2048) (4157/524288) (by norm_num) hx28
  have hc28 : (-3390774169/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6663943711/10000000000) := cos_encl2 _ (8141/2048) (isub (-3390774169/5000000000) (-6663943711/10000000000) (imul_py (-3361425843/5000000000) (-6722640363/10000000000) pt263.1 hd28.1 (by norm_num)) (imul_nx (-14674163/2500000000) (14674163/2500000000) pt263.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-372811361/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3674692789/5000000000) := sin_encl2 _ (8141/2048) (iadd (-372811361/500000000) (-3674692789/5000000000) (imul_py (-7402922749/10000000000) (-7402690049/10000000000) pt263.2 hd28.1 (by norm_num)) (imul_nx (-53304471/10000000000) (53304471/10000000000) pt263.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1125176441/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1077249551/10000000000) := imul_px (-1125176441/10000000000) (-1077249551/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-309279341/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1485067/12500000) := imul_px (-309279341/2500000000) (-1485067/12500000) hp28 hs28 (by norm_num)
  have hS28 : (-2000366291/625000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-30600154667/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (9080614157/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (19430259107/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2660545/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1365735/8388608) := rpow_mid 29 (by norm_num) rp235 rp236 h1 h2
  have hx29 : (131373/32768) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (131891/32768) := imul_nn (131373/32768) (131891/32768) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8227/2048) (259/32768) (by norm_num) hx29
  have hc29 : (-1293368773/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3172629651/5000000000) := cos_encl2 _ (8227/2048) (isub (-1293368773/2000000000) (-3172629651/5000000000) (imul_py (-6406151639/10000000000) (-800743941/1250000000) pt264.1 hd29.1 (by norm_num)) (imul_nx (-30346113/5000000000) (30346113/5000000000) pt264.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-966156951/1250000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7627746627/10000000000) := sin_encl2 _ (8227/2048) (iadd (-966156951/1250000000) (-7627746627/10000000000) (imul_py (-7678621047/10000000000) (-1919595297/2500000000) pt264.2 hd29.1 (by norm_num)) (imul_nx (-50634561/10000000000) (50634561/10000000000) pt264.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-21057117/200000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1006236547/10000000000) := imul_px (-21057117/200000000) (-1006236547/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1258386959/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-9450113/78125000) := imul_px (-1258386959/10000000000) (-9450113/78125000) hp29 hs29 (by norm_num)
  have hS29 : (-16529358253/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-15803195607/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (3380568271/2000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (18220644643/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2611673/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2682005/16777216) := rpow_mid 30 (by norm_num) rp325 rp326 h1 h2
  have hx30 : (4246261/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4263179/1048576) := imul_nn (4246261/1048576) (4263179/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4155/1024) (8459/1048576) (by norm_num) hx30
  have hc30 : (-769221239/1250000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1205119379/2000000000) := cos_encl2 _ (4155/1024) (isub (-769221239/1250000000) (-1205119379/2000000000) (imul_py (-6089782483/10000000000) (-1522396081/2500000000) pt265.1 hd30.1 (by norm_num)) (imul_nx (-63987429/10000000000) (63987429/10000000000) pt265.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3990498147/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7882484047/10000000000) := sin_encl2 _ (4155/1024) (iadd (-3990498147/5000000000) (-7882484047/10000000000) (imul_py (-396593461/500000000) (-7931611121/10000000000) pt265.2 hd30.1 (by norm_num)) (imul_nx (-24563537/5000000000) (24563537/5000000000) pt265.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-122967673/1250000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-937991661/10000000000) := imul_px (-122967673/1250000000) (-937991661/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1275841711/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-306762319/2500000000) := imul_px (-1275841711/10000000000) (-306762319/2500000000) hp30 hs30 (by norm_num)
  have hS30 : (-3404245789/1000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-260355063/80000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3906749911/2500000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (16993595367/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have e1 := imul_nx (1474667349/1000000000) (7845722717/5000000000) hM hS30 (by norm_num)
  have e2 := imul_nn (18605896451/10000000000) (20312656963/10000000000) hT hI30 (by norm_num)
  have e3 := icmul (-368903019/125000000) (-2813974983/1000000000) (((30:ℕ)):ℝ) (by positivity) hr30 (by norm_num)
  have hPR : (3840328421/10000000000) ≤ PRe 30 σ t ∧ PRe 30 σ t ≤ (7864352567/10000000000) := iadd (3840328421/10000000000) (7864352567/10000000000) (iadd (33352569941/10000000000) (36004102397/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-40691375447/10000000000) (-1937407793/500000000) hT hS30 (by norm_num)
  have f2 := imul_py (-1566597073/2000000000) (-7080984213/10000000000) hM hI30 (by norm_num)
  have f3 := icmul (-3827525133/1000000000) (-920286957/250000000) (((30:ℕ)):ℝ) (by positivity) hi30 (by norm_num)
  have hPI : (1600543523/5000000000) ≤ PIm 30 σ t ∧ PIm 30 σ t ≤ (1472016167/2000000000) := isub (1600543523/5000000000) (1472016167/2000000000) (isub (-16805195617/5000000000) (-6183034099/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3840328421/10000000000)^2 ≤ PRe 30 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1600543523/5000000000)^2 ≤ PIm 30 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 30 σ t (69/128) (35/64) (153/128) (2682005/16777216) (3840328421/10000000000) (1600543523/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp30.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (153/128) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨32, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (153/128) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp181 rp182 h1 h2
  have hx2 : (868619/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (868619/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (425/512) (1781/1048576) (by norm_num) hx2
  have hc2 : (6735636721/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (845089461/1250000000) := cos_encl2 _ (425/512) (isub (6735636721/10000000000) (845089461/1250000000) (imul_nn (6748171337/10000000000) (421761317/625000000) pt281.1 hd2.1 (by norm_num)) (imul_px (-1566827/1250000000) (1566827/1250000000) pt281.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1473673709/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7391302681/10000000000) := sin_encl2 _ (425/512) (iadd (1473673709/2000000000) (7391302681/10000000000) (imul_nn (737983029/1000000000) (922480117/1250000000) pt281.2 hd2.1 (by norm_num)) (imul_px (-2292349/2000000000) (2292349/2000000000) pt281.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (230527521/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4652847019/10000000000) := imul_nn (230527521/500000000) (4652847019/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5043656019/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1271707103/2500000000) := imul_nn (5043656019/10000000000) (1271707103/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (730527521/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14652847019/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5043656019/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1271707103/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp183 rp184 h1 h2
  have hx3 : (688487/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691353/524288) := imul_nn (688487/524288) (691353/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2695/2048) (1433/524288) (by norm_num) hx3
  have hc3 : (2494818257/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (636931573/2500000000) := cos_encl2 _ (2695/2048) (isub (2494818257/10000000000) (636931573/2500000000) (imul_nn (504253513/2000000000) (315159623/1250000000) pt282.1 hd3.1 (by norm_num)) (imul_px (-6612327/2500000000) (6612327/2500000000) pt282.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4835006171/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4841915477/5000000000) := sin_encl2 _ (2695/2048) (iadd (4835006171/5000000000) (4841915477/5000000000) (imul_nn (4838451787/5000000000) (4838469861/5000000000) pt282.2 hd3.1 (by norm_num)) (imul_px (-215351/312500000) (215351/312500000) pt282.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (342021283/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (176142721/1250000000) := imul_nn (342021283/2500000000) (176142721/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (5302751043/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5356105447/10000000000) := imul_nn (5302751043/10000000000) (5356105447/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (499332361/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16061988787/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5173203531/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10442933859/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp185 rp186 h1 h2
  have hx4 : (868619/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/524288) := imul_nn (868619/524288) (872181/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (425/256) (1781/524288) (by norm_num) hx4
  have hc4 : (-231561197/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-429285477/5000000000) := cos_encl2 _ (425/256) (isub (-231561197/2500000000) (-429285477/5000000000) (imul_py (-446205223/5000000000) (-55775331/625000000) pt283.1 hd4.1 (by norm_num)) (imul_px (-16917171/5000000000) (16917171/5000000000) pt283.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1991402321/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (996313209/1000000000) := sin_encl2 _ (425/256) (iadd (1991402321/2000000000) (996313209/1000000000) (imul_nn (9960043113/10000000000) (4980050291/5000000000) pt283.2 hd4.1 (by norm_num)) (imul_nx (-757877/2500000000) (757877/2500000000) pt283.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-219355207/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-402276329/10000000000) := imul_px (-219355207/5000000000) (-402276329/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1166318889/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (943795821/2000000000) := imul_nn (1166318889/2500000000) (943795821/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (7769962569/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7829856229/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7505841309/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3790478241/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp187 rp188 h1 h2
  have hx5 : (1008615/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1012761/524288) := imul_nn (1008615/524288) (1012761/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (987/512) (2073/524288) (by norm_num) hx5
  have hc5 : (-3531116371/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-27655957/80000000) := cos_encl2 _ (987/512) (isub (-3531116371/10000000000) (-27655957/80000000) (imul_py (-698813831/2000000000) (-3494041841/10000000000) pt284.1 hd5.1 (by norm_num)) (imul_px (-2315451/625000000) (2315451/625000000) pt284.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4677911127/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9383526133/10000000000) := sin_encl2 _ (987/512) (iadd (4677911127/5000000000) (9383526133/10000000000) (imul_nn (2342409393/2500000000) (1873942163/2000000000) pt284.2 hd5.1 (by norm_num)) (imul_nx (-6907659/5000000000) (6907659/5000000000) pt284.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-741470169/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1433670383/10000000000) := imul_px (-741470169/5000000000) (-1433670383/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1940003779/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (19703697/50000000) := imul_nn (1940003779/5000000000) (19703697/50000000) hp5 hs5 (by norm_num)
  have hS5 : (17571231/12500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (569041683/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (295182659/156250000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4775663091/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp189 rp190 h1 h2
  have hx6 : (561437/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563683/262144) := imul_nn (561437/262144) (563683/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4395/2048) (1123/262144) (by norm_num) hx6
  have hc6 : (-219038791/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2702014381/5000000000) := cos_encl2 _ (4395/2048) (isub (-219038791/400000000) (-2702014381/5000000000) (imul_py (-1360006057/2500000000) (-5439974309/10000000000) pt285.1 hd6.1 (by norm_num)) (imul_px (-35945547/10000000000) (35945547/10000000000) pt285.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (130741483/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8414141003/10000000000) := sin_encl2 _ (4395/2048) (iadd (130741483/156250000) (8414141003/10000000000) (imul_nn (419537973/500000000) (1678167291/2000000000) pt285.2 hd6.1 (by norm_num)) (imul_nx (-5826137/2500000000) (5826137/2500000000) pt285.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-521109563/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2028457911/10000000000) := imul_px (-521109563/2500000000) (-2028457911/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (314081047/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1601429343/5000000000) := imul_nn (314081047/1000000000) (1601429343/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2993136637/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3049396041/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11016250323/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (446110221/200000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp191 rp192 h1 h2
  have hx7 : (2438957/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2448595/1048576) := imul_nn (2438957/1048576) (2448595/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4773/2048) (4819/1048576) (by norm_num) hx7
  have hc7 : (-69208667/100000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6854156009/10000000000) := cos_encl2 _ (4773/2048) (isub (-69208667/100000000) (-6854156009/10000000000) (imul_py (-6887547723/10000000000) (-3443737493/5000000000) pt286.1 hd7.1 (by norm_num)) (imul_px (-33318977/10000000000) (33318977/10000000000) pt286.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7218213831/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7281597381/10000000000) := sin_encl2 _ (4773/2048) (iadd (7218213831/10000000000) (7281597381/10000000000) (imul_nn (1812466831/2500000000) (453121493/625000000) pt286.2 hd7.1 (by norm_num)) (imul_nx (-31653493/10000000000) (31653493/10000000000) pt286.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-242437599/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1182390217/5000000000) := imul_px (-242437599/1000000000) (-1182390217/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1245192757/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2550739759/10000000000) := imul_nn (1245192757/5000000000) (2550739759/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (4774085279/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (983280373/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (306536077/125000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24856250809/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp193 rp194 h1 h2
  have hx8 : (2605857/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2616543/1048576) := imul_nn (2605857/1048576) (2616543/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1275/512) (5343/1048576) (by norm_num) hx8
  have hc8 : (-7983502761/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7921615053/10000000000) := cos_encl2 _ (1275/512) (isub (-7983502761/10000000000) (-7921615053/10000000000) (imul_py (-248519079/312500000) (-3976253643/5000000000) pt287.1 hd8.1 (by norm_num)) (imul_px (-30892233/10000000000) (30892233/10000000000) pt287.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3011035209/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6103193891/10000000000) := sin_encl2 _ (1275/512) (iadd (3011035209/5000000000) (6103193891/10000000000) (imul_nn (6062592801/10000000000) (1515667877/2500000000) pt287.2 hd8.1 (by norm_num)) (imul_nx (-40522383/10000000000) (40522383/10000000000) pt287.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-520477231/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1270299633/5000000000) := imul_px (-520477231/2000000000) (-1270299633/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (965691187/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1989460987/10000000000) := imul_nn (965691187/5000000000) (1989460987/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (6945784403/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (455762779/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13227134267/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6711427949/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp195 rp196 h1 h2
  have hx9 : (2753587/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2764749/1048576) := imul_nn (2753587/1048576) (2764749/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5389/2048) (5581/1048576) (by norm_num) hx9
  have hc9 : (-1750448639/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8700130791/10000000000) := cos_encl2 _ (5389/2048) (isub (-1750448639/2000000000) (-8700130791/10000000000) (imul_py (-4363124397/5000000000) (-1090765649/1250000000) pt288.1 hd9.1 (by norm_num)) (imul_px (-25994401/10000000000) (25994401/10000000000) pt288.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2418698133/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4930355603/10000000000) := sin_encl2 _ (5389/2048) (iadd (2418698133/5000000000) (4930355603/10000000000) (imul_nn (976768269/2000000000) (1220977631/2500000000) pt288.2 hd9.1 (by norm_num)) (imul_nx (-46445079/10000000000) (46445079/10000000000) pt288.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1338730881/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-654054909/2500000000) := imul_px (-1338730881/5000000000) (-654054909/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (1454655269/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (754140299/5000000000) := imul_nn (1454655269/10000000000) (754140299/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (4268322641/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1168996207/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (27908923803/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14176996197/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp197 rp198 h1 h2
  have hx10 : (721501/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (724387/262144) := imul_nn (721501/262144) (724387/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (353/128) (1443/262144) (by norm_num) hx10
  have hc10 : (-9293169487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9251807379/10000000000) := cos_encl2 _ (353/128) (isub (-9293169487/10000000000) (-9251807379/10000000000) (imul_py (-370902347/400000000) (-9272418191/10000000000) pt289.1 hd10.1 (by norm_num)) (imul_px (-5152703/2500000000) (5152703/2500000000) pt289.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3693184527/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1897662431/5000000000) := sin_encl2 _ (353/128) (iadd (3693184527/10000000000) (1897662431/5000000000) (imul_nn (374422633/1000000000) (3744283059/10000000000) pt289.2 hd10.1 (by norm_num)) (imul_nx (-51041803/10000000000) (51041803/10000000000) pt289.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1342986397/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-328292797/1250000000) := imul_px (-1342986397/5000000000) (-328292797/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1048396991/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1096949683/10000000000) := imul_nn (1048396991/10000000000) (1096949683/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1582349847/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (512410613/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14478660397/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (29450942077/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp199 rp200 h1 h2
  have hx11 : (375683/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (377213/131072) := imul_nn (375683/131072) (377213/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2941/1024) (765/131072) (by norm_num) hx11
  have hc11 : (-4827261403/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9623276881/10000000000) := cos_encl2 _ (2941/1024) (isub (-4827261403/5000000000) (-9623276881/10000000000) (imul_py (-9638981931/10000000000) (-2409704439/2500000000) pt290.1 hd11.1 (by norm_num)) (imul_px (-124327/80000000) (124327/80000000) pt290.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2606407381/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2718968317/10000000000) := sin_encl2 _ (2941/1024) (iadd (2606407381/10000000000) (2718968317/10000000000) (imul_nn (665666293/2500000000) (1331355263/5000000000) pt290.2 hd11.1 (by norm_num)) (imul_nx (-56257791/10000000000) (56257791/10000000000) pt290.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2650667851/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-32413139/125000000) := imul_px (-2650667851/10000000000) (-32413139/125000000) hp11 hc11 (by norm_num)
  have hi11 : (702312493/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (373248997/5000000000) := imul_nn (702312493/10000000000) (373248997/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-267079501/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-135852167/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (29659633287/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (30197440071/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp201 rp202 h1 h2
  have hx12 : (1557261/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1563379/524288) := imul_nn (1557261/524288) (1563379/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6095/2048) (3059/524288) (by norm_num) hx12
  have hc12 : (-9872943957/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-985354953/1000000000) := cos_encl2 _ (6095/2048) (isub (-9872943957/10000000000) (-985354953/1000000000) (imul_py (-9863330687/10000000000) (-24657907/25000000) pt291.1 hd12.1 (by norm_num)) (imul_px (-961327/1000000000) (961327/1000000000) pt291.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1590060593/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1705185413/10000000000) := sin_encl2 _ (6095/2048) (iadd (1590060593/10000000000) (1705185413/10000000000) (imul_nn (82380449/500000000) (823818513/5000000000) pt291.2 hd12.1 (by norm_num)) (imul_nx (-57548387/10000000000) (57548387/10000000000) pt291.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2586430267/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1265858527/5000000000) := imul_px (-2586430267/10000000000) (-1265858527/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (20427073/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (223355019/5000000000) := imul_nn (20427073/500000000) (223355019/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-3654748271/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1537562861/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (30068174747/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (30644150109/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp203 rp204 h1 h2
  have hx13 : (1607265/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1613727/524288) := imul_nn (1607265/524288) (1613727/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6291/2048) (3231/524288) (by norm_num) hx13
  have hc13 : (-1995987597/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1994230121/2000000000) := cos_encl2 _ (6291/2048) (isub (-1995987597/2000000000) (-1994230121/2000000000) (imul_py (-997563901/1000000000) (-498772479/500000000) pt292.1 hd13.1 (by norm_num)) (imul_px (-171959/400000000) (171959/400000000) pt292.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (39756033/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (75906239/1000000000) := sin_encl2 _ (6291/2048) (iadd (39756033/625000000) (75906239/1000000000) (imul_nn (139514567/2000000000) (697586083/10000000000) pt292.2 hd13.1 (by norm_num)) (imul_nx (-61476307/10000000000) (61476307/10000000000) pt292.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2504050021/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-490441521/2000000000) := imul_px (-2504050021/10000000000) (-490441521/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (7821769/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (190455111/10000000000) := imul_nn (7821769/500000000) (190455111/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1539699573/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5527333327/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (30224610127/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1541730261/500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp205 rp206 h1 h2
  have hx14 : (3307649/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3320703/1048576) := imul_nn (3307649/1048576) (3320703/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6473/2048) (6527/1048576) (by norm_num) hx14
  have hc14 : (-9999371023/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-199936113/200000000) := cos_encl2 _ (6473/2048) (isub (-9999371023/10000000000) (-199936113/200000000) (imul_py (-1999637037/2000000000) (-156218617/156250000) pt293.1 hd14.1 (by norm_num)) (imul_nx (-592919/5000000000) (592919/5000000000) pt293.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-252742279/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-128268533/10000000000) := sin_encl2 _ (6473/2048) (iadd (-252742279/10000000000) (-128268533/10000000000) (imul_py (-47626813/2500000000) (-4762589/250000000) pt293.2 hd14.1 (by norm_num)) (imul_nx (-62235027/10000000000) (62235027/10000000000) pt293.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-120533663/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2360870451/10000000000) := imul_px (-120533663/500000000) (-2360870451/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-30465869/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-6058443/2000000000) := imul_px (-30465869/5000000000) (-6058443/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-133897993/156250000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3944101889/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (30163678389/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6160862601/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp207 rp208 h1 h2
  have hx15 : (848473/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (851879/262144) := imul_nn (848473/262144) (851879/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3321/1024) (1703/262144) (by norm_num) hx15
  have hc15 : (-9955047753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9941663471/10000000000) := cos_encl2 _ (3321/1024) (isub (-9955047753/10000000000) (-9941663471/10000000000) (imul_py (-4974230289/5000000000) (-4974125323/5000000000) pt294.1 hd15.1 (by norm_num)) (imul_nx (-263487/400000000) (263487/400000000) pt294.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-215719597/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-949317641/10000000000) := sin_encl2 _ (3321/1024) (iadd (-215719597/2000000000) (-949317641/10000000000) (imul_py (-7921629/78125000) (-506973557/5000000000) pt294.2 hd15.1 (by norm_num)) (imul_nx (-64629473/10000000000) (64629473/10000000000) pt294.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-462473629/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2260913277/10000000000) := imul_px (-462473629/2000000000) (-2260913277/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-125268893/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-53972981/2500000000) := imul_px (-125268893/5000000000) (-53972981/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-10881839697/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2029823411/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (29913140603/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (30588421081/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp209 rp210 h1 h2
  have hx16 : (434387/131072) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (436141/131072) := imul_nn (434387/131072) (436141/131072) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6801/2048) (877/131072) (by norm_num) hx16
  have hc16 : (-9851778229/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4913852283/5000000000) := cos_encl2 _ (6801/2048) (isub (-9851778229/10000000000) (-4913852283/5000000000) (imul_py (-9839851529/10000000000) (-4919815633/5000000000) pt295.1 hd16.1 (by norm_num)) (imul_nx (-119267/100000000) (119267/100000000) pt295.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-462085657/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-858313123/5000000000) := sin_encl2 _ (6801/2048) (iadd (-462085657/2500000000) (-858313123/5000000000) (imul_py (-445626097/2500000000) (-891232243/5000000000) pt295.2 hd16.1 (by norm_num)) (imul_nx (-411489/62500000) (411489/62500000) pt295.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-221013581/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1078744661/5000000000) := imul_px (-221013581/1000000000) (-1078744661/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-6478983/156250000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-376853289/10000000000) := imul_px (-6478983/156250000) (-376853289/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-13091975507/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12306606377/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (29498485691/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1888222987/625000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp211 rp212 h1 h2
  have hx17 : (221923/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (222813/65536) := imul_nn (221923/65536) (222813/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6949/2048) (445/65536) (by norm_num) hx17
  have hc17 : (-9702363643/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9668348223/10000000000) := cos_encl2 _ (6949/2048) (isub (-9702363643/10000000000) (-9668348223/10000000000) (imul_py (-4842733787/5000000000) (-2421311073/2500000000) pt296.1 hd17.1 (by norm_num)) (imul_nx (-16896069/10000000000) (16896069/10000000000) pt296.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-31926027/125000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2422493023/10000000000) := sin_encl2 _ (6949/2048) (iadd (-31926027/125000000) (-2422493023/10000000000) (imul_py (-1244158137/5000000000) (-2488258909/10000000000) pt296.2 hd17.1 (by norm_num)) (imul_nx (-32882943/5000000000) (32882943/5000000000) pt296.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2106633211/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1026644977/5000000000) := imul_px (-2106633211/10000000000) (-1026644977/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-110911413/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-257235283/5000000000) := imul_px (-110911413/2000000000) (-257235283/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-7599304359/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-14359896331/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (14471964313/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (14848548613/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp213 rp214 h1 h2
  have hx18 : (1811361/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1818719/524288) := imul_nn (1811361/524288) (1818719/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3545/1024) (3679/524288) (by norm_num) hx18
  have hc18 : (-594589851/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9469013997/10000000000) := cos_encl2 _ (3545/1024) (isub (-594589851/625000000) (-9469013997/10000000000) (imul_py (-4745671323/5000000000) (-9491108967/10000000000) pt297.1 hd18.1 (by norm_num)) (imul_nx (-2209497/1000000000) (2209497/1000000000) pt297.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-321531841/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3082036809/10000000000) := sin_encl2 _ (3545/1024) (iadd (-321531841/1000000000) (-3082036809/10000000000) (imul_py (-3148716371/10000000000) (-24598741/78125000) pt297.2 hd18.1 (by norm_num)) (imul_nx (-66602039/10000000000) (66602039/10000000000) pt297.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-250367197/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-194906959/1000000000) := imul_px (-250367197/1250000000) (-194906959/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (-135389169/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-634395959/10000000000) := imul_px (-135389169/2000000000) (-634395959/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-8600773147/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16308965921/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (28266982781/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (29062701267/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp215 rp216 h1 h2
  have hx19 : (1845183/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1852481/524288) := imul_nn (1845183/524288) (1852481/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3611/1024) (3649/524288) (by norm_num) hx19
  have hc19 : (-1161869363/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9242482301/10000000000) := cos_encl2 _ (3611/1024) (isub (-1161869363/1250000000) (-9242482301/10000000000) (imul_py (-185376617/200000000) (-1853721271/2000000000) pt298.1 hd19.1 (by norm_num)) (imul_nx (-13062027/5000000000) (13062027/5000000000) pt298.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3818011933/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3688900467/10000000000) := sin_encl2 _ (3611/1024) (iadd (-3818011933/10000000000) (-3688900467/10000000000) (imul_py (-469187707/1250000000) (-469176343/1250000000) pt298.2 hd19.1 (by norm_num)) (imul_nx (-64510277/10000000000) (64510277/10000000000) pt298.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-950362969/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-184701279/1000000000) := imul_px (-950362969/5000000000) (-184701279/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-780745511/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-184296981/2500000000) := imul_px (-780745511/10000000000) (-184296981/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-2387784029/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18155978711/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2748623727/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (28325513343/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp217 rp218 h1 h2
  have hx20 : (1877389/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1884787/524288) := imul_nn (1877389/524288) (1884787/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1837/512) (3699/524288) (by norm_num) hx20
  have hc20 : (-1810192897/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-561864667/625000000) := cos_encl2 _ (1837/512) (isub (-1810192897/2000000000) (-561864667/625000000) (imul_py (-9020511833/10000000000) (-2255071831/2500000000) pt299.1 hd20.1 (by norm_num)) (imul_nx (-7613163/2500000000) (7613163/2500000000) pt299.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-547491633/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2126270557/5000000000) := sin_encl2 _ (1837/512) (iadd (-547491633/1250000000) (-2126270557/5000000000) (imul_py (-4316290803/10000000000) (-34529467/80000000) pt299.2 hd20.1 (by norm_num)) (imul_nx (-63642261/10000000000) (63642261/10000000000) pt299.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-900178769/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1746829863/10000000000) := imul_px (-900178769/5000000000) (-1746829863/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-871227097/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-826318401/10000000000) := imul_px (-871227097/10000000000) (-826318401/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2090262977/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-9951404287/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (26615010173/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (13749597471/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp219 rp220 h1 h2
  have hx21 : (3815931/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3831301/1048576) := imul_nn (3815931/1048576) (3831301/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1867/512) (7685/1048576) (by norm_num) hx21
  have hc21 : (-8787719793/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2179145563/2500000000) := cos_encl2 _ (1867/512) (isub (-8787719793/10000000000) (-2179145563/2500000000) (imul_py (-8752268553/10000000000) (-2188008373/2500000000) pt300.1 hd21.1 (by norm_num)) (imul_nx (-886281/250000000) (886281/250000000) pt300.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4901272013/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4772851573/10000000000) := sin_encl2 _ (1867/512) (iadd (-4901272013/10000000000) (-4772851573/10000000000) (imul_py (-4837126749/10000000000) (-4836996837/10000000000) pt300.2 hd21.1 (by norm_num)) (imul_nx (-4009079/625000000) (4009079/625000000) pt300.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-53206871/312500000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-206142347/1250000000) := imul_px (-53206871/312500000) (-206142347/1250000000) hp21 hc21 (by norm_num)
  have hi21 : (-474810493/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-903002389/10000000000) := imul_px (-474810493/5000000000) (-903002389/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-11302624821/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-431038947/200000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (25665389187/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (26596192553/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp221 rp222 h1 h2
  have hx22 : (1937119/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1944865/524288) := imul_nn (1937119/524288) (1944865/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3791/1024) (3873/524288) (by norm_num) hx22
  have hc22 : (-2127217979/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8430092099/10000000000) := cos_encl2 _ (3791/1024) (isub (-2127217979/2500000000) (-8430092099/10000000000) (imul_py (-1693919511/2000000000) (-423468323/500000000) pt301.1 hd22.1 (by norm_num)) (imul_nx (-39274361/10000000000) (39274361/10000000000) pt301.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-107582727/200000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5253858719/10000000000) := sin_encl2 _ (3791/1024) (iadd (-107582727/200000000) (-5253858719/10000000000) (imul_py (-5316570067/10000000000) (-2658212501/5000000000) pt301.2 hd22.1 (by norm_num)) (imul_nx (-62566283/10000000000) (62566283/10000000000) pt301.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1607765061/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-777435977/5000000000) := imul_px (-1607765061/10000000000) (-777435977/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-508198241/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-3028243/31250000) := imul_px (-508198241/5000000000) (-3028243/31250000) hp22 hs22 (by norm_num)
  have hS22 : (-24213014703/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-2888352413/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (4929798541/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (25627154793/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp223 rp224 h1 h2
  have hx23 : (3929953/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3945631/1048576) := imul_nn (3929953/1048576) (3945631/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7691/2048) (7839/1048576) (by norm_num) hx23
  have hc23 : (-8217834217/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4065744939/5000000000) := cos_encl2 _ (7691/2048) (isub (-8217834217/10000000000) (-4065744939/5000000000) (imul_py (-8174776267/10000000000) (-2043636957/2500000000) pt302.1 hd23.1 (by norm_num)) (imul_nx (-861159/200000000) (861159/200000000) pt302.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5820716971/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-569832917/1000000000) := sin_encl2 _ (7691/2048) (iadd (-5820716971/10000000000) (-569832917/1000000000) (imul_py (-1151920709/2000000000) (-1439860649/2500000000) pt302.2 hd23.1 (by norm_num)) (imul_nx (-30556713/5000000000) (30556713/5000000000) pt302.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-758003769/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1463776803/10000000000) := imul_px (-758003769/5000000000) (-1463776803/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-4295171/40000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-256443843/2500000000) := imul_px (-4295171/40000000) (-256443843/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (-25729022241/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-24570596107/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (4715039991/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (24601379421/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (378103/2097152) := rpow_mid 24 (by norm_num) rp225 rp226 h1 h2
  have hx24 : (1991581/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1999459/524288) := imul_nn (1991581/524288) (1999459/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7795/2048) (3939/524288) (by norm_num) hx24
  have hc24 : (-7918217963/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-782532799/1000000000) := cos_encl2 _ (7795/2048) (isub (-7918217963/10000000000) (-782532799/1000000000) (imul_py (-7871884061/10000000000) (-1967915473/2500000000) pt303.1 hd24.1 (by norm_num)) (imul_nx (-23166951/5000000000) (23166951/5000000000) pt303.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-778283461/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1526952493/2500000000) := sin_encl2 _ (7795/2048) (iadd (-778283461/1250000000) (-1526952493/2500000000) (imul_py (-3083562929/5000000000) (-3083475901/5000000000) pt303.2 hd24.1 (by norm_num)) (imul_nx (-5914183/1000000000) (5914183/1000000000) pt303.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-713801853/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-275251167/2000000000) := imul_px (-713801853/5000000000) (-275251167/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (-17539937/156250000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1074192561/10000000000) := imul_px (-17539937/156250000) (-1074192561/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-27156625947/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-12973425971/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (22452643987/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (1176359343/500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (721375/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (739747/4194304) := rpow_mid 25 (by norm_num) rp227 rp228 h1 h2
  have hx25 : (1008549/262144) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (1012571/262144) := imul_nn (1008549/262144) (1012571/262144) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7895/2048) (2011/262144) (by norm_num) hx25
  have hc25 : (-1522338731/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-938883571/1250000000) := cos_encl2 _ (7895/2048) (isub (-1522338731/2000000000) (-938883571/1250000000) (imul_py (-189037309/250000000) (-7561269863/10000000000) pt304.1 hd25.1 (by norm_num)) (imul_nx (-10040259/2000000000) (10040259/2000000000) pt304.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-412624941/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3242896347/5000000000) := sin_encl2 _ (7895/2048) (iadd (-412624941/625000000) (-3242896347/5000000000) (imul_py (-3271996077/5000000000) (-1635949899/2500000000) pt304.2 hd25.1 (by norm_num)) (imul_nx (-29003451/5000000000) (29003451/5000000000) pt304.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1342470061/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-322955673/2500000000) := imul_px (-1342470061/10000000000) (-322955673/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (-582195401/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1115486313/10000000000) := imul_px (-582195401/5000000000) (-1115486313/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-3562387001/1250000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-13619337317/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (4257650637/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (22411700547/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (706067/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2897085/16777216) := rpow_mid 26 (by norm_num) rp229 rp230 h1 h2
  have hx26 : (4083149/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4099635/1048576) := imul_nn (4083149/1048576) (4099635/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7991/2048) (8243/1048576) (by norm_num) hx26
  have hc26 : (-7300721303/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3596076661/5000000000) := cos_encl2 _ (7991/2048) (isub (-7300721303/10000000000) (-3596076661/5000000000) (imul_py (-1811637317/2500000000) (-7246325357/10000000000) pt305.1 hd26.1 (by norm_num)) (imul_nx (-10834407/2000000000) (10834407/2000000000) pt305.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6948085313/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1366788029/2000000000) := sin_encl2 _ (7991/2048) (iadd (-6948085313/10000000000) (-1366788029/2000000000) (imul_py (-6891119193/10000000000) (-1378181253/2000000000) pt305.2 hd26.1 (by norm_num)) (imul_nx (-1424153/250000000) (1424153/250000000) pt305.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-19698227/156250000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-302680857/2500000000) := imul_px (-19698227/156250000) (-302680857/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (-1199793443/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-287605501/2500000000) := imul_px (-1199793443/10000000000) (-287605501/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (-3719972817/1250000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-14224699031/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (10044229871/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (21261278543/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2766575/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2838741/16777216) := rpow_mid 27 (by norm_num) rp231 rp232 h1 h2
  have hx27 : (4130893/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4147123/1048576) := imul_nn (4130893/1048576) (4147123/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2021/512) (8115/1048576) (by norm_num) hx27
  have hc27 : (-139641629/200000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-274809229/400000000) := cos_encl2 _ (2021/512) (isub (-139641629/200000000) (-274809229/400000000) (imul_py (-6926259797/10000000000) (-3463026189/5000000000) pt306.1 hd27.1 (by norm_num)) (imul_nx (-55821653/10000000000) (55821653/10000000000) pt306.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1816643007/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7159150443/10000000000) := sin_encl2 _ (2021/512) (iadd (-1816643007/2500000000) (-7159150443/10000000000) (imul_py (-3606484619/5000000000) (-7212753233/10000000000) pt306.2 hd27.1 (by norm_num)) (imul_nx (-5360279/1000000000) (5360279/1000000000) pt306.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-590691593/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1132905993/10000000000) := imul_px (-590691593/5000000000) (-1132905993/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1229519603/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1180549063/10000000000) := imul_px (-1229519603/10000000000) (-1180549063/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-15470582861/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-5916460811/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (18858940139/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (502018237/250000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2712095/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2783631/16777216) := rpow_mid 28 (by norm_num) rp233 rp234 h1 h2
  have hx28 : (1044067/262144) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1048221/262144) := imul_nn (1044067/262144) (1048221/262144) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8173/2048) (2077/262144) (by norm_num) hx28
  have hc28 : (-6665844459/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6546678339/10000000000) := cos_encl2 _ (8173/2048) (isub (-6665844459/10000000000) (-6546678339/10000000000) (imul_py (-165159127/250000000) (-3303078859/5000000000) pt307.1 hd28.1 (by norm_num)) (imul_nx (-59479379/10000000000) (59479379/10000000000) pt307.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-7559402439/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1863620169/2500000000) := sin_encl2 _ (8173/2048) (iadd (-7559402439/10000000000) (-1863620169/2500000000) (imul_py (-3753529687/5000000000) (-7506823741/10000000000) pt307.2 hd28.1 (by norm_num)) (imul_nx (-10468613/2000000000) (10468613/2000000000) pt307.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-552989581/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-529146599/5000000000) := imul_px (-552989581/5000000000) (-529146599/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (-627117961/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-602521293/5000000000) := imul_px (-627117961/5000000000) (-602521293/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-8011786221/2500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-30640597253/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (17604704217/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (9437843447/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2660545/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1365735/8388608) := rpow_mid 29 (by norm_num) rp235 rp236 h1 h2
  have hx29 : (4220177/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4237039/1048576) := imul_nn (4220177/1048576) (4237039/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8259/2048) (8431/1048576) (by norm_num) hx29
  have hc29 : (-634793273/1000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3111328131/5000000000) := cos_encl2 _ (8259/2048) (isub (-634793273/1000000000) (-3111328131/5000000000) (imul_py (-3142698041/5000000000) (-628519291/1000000000) pt308.1 hd29.1 (by norm_num)) (imul_nx (-7817081/1250000000) (7817081/1250000000) pt308.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7828313057/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7726987093/10000000000) := sin_encl2 _ (8259/2048) (iadd (-7828313057/10000000000) (-7726987093/10000000000) (imul_py (-7777775781/10000000000) (-7777524369/10000000000) pt308.2 hd29.1 (by norm_num)) (imul_nx (-12634319/2500000000) (12634319/2500000000) pt308.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1033496131/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-493397027/5000000000) := imul_px (-1033496131/10000000000) (-493397027/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-637257167/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1225352101/10000000000) := imul_px (-637257167/5000000000) (-1225352101/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-6616128203/2000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-31627391307/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (16330189883/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (17650334793/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2611673/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2682005/16777216) := rpow_mid 30 (by norm_num) rp325 rp326 h1 h2
  have hx30 : (4262511/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4279697/1048576) := imul_nn (4262511/1048576) (4279697/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4171/1024) (8593/1048576) (by norm_num) hx30
  have hc30 : (-188465049/312500000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2949567769/5000000000) := cos_encl2 _ (4171/1024) (isub (-188465049/312500000) (-2949567769/5000000000) (imul_py (-5965108703/10000000000) (-5964908403/10000000000) pt309.1 hd30.1 (by norm_num)) (imul_nx (-13154573/2000000000) (13154573/2000000000) pt309.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-4037466791/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7976896861/10000000000) := sin_encl2 _ (4171/1024) (iadd (-4037466791/5000000000) (-7976896861/10000000000) (imul_py (-8026049973/10000000000) (-802578047/1000000000) pt309.2 hd30.1 (by norm_num)) (imul_nx (-48883609/10000000000) (48883609/10000000000) pt309.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-482048229/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-183661139/2000000000) := imul_px (-482048229/5000000000) (-183661139/2000000000) hp30 hc30 (by norm_num)
  have hi30 : (-645429261/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-248349263/2000000000) := imul_px (-645429261/5000000000) (-248349263/2000000000) hp30 hs30 (by norm_num)
  have hS30 : (-34044737473/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-16272848501/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (15039331361/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (8204294239/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1282629/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2635015/16777216) := rpow_mid 31 (by norm_num) rp327 rp328 h1 h2
  have hx31 : (4304077/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4321075/1048576) := imul_nn (4304077/1048576) (4321075/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8423/2048) (8499/1048576) (by norm_num) hx31
  have hc31 : (-1427501061/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-278799521/500000000) := cos_encl2 _ (8423/2048) (isub (-1427501061/2500000000) (-278799521/500000000) (imul_py (-2821545007/5000000000) (-112858093/200000000) pt310.1 hd31.1 (by norm_num)) (imul_nx (-6691423/1000000000) (6691423/1000000000) pt310.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-415068769/500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8209626571/10000000000) := sin_encl2 _ (8423/2048) (iadd (-415068769/500000000) (-8209626571/10000000000) (imul_py (-4127818283/5000000000) (-1651073077/2000000000) pt310.2 hd31.1 (by norm_num)) (imul_nx (-22869407/5000000000) (22869407/5000000000) pt310.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-896808317/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-426288069/5000000000) := imul_px (-896808317/10000000000) (-426288069/5000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1303806821/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-313815627/2500000000) := imul_px (-1303806821/10000000000) (-313815627/2500000000) hp31 hs31 (by norm_num)
  have hS31 : (-3494154579/1000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-1669913657/500000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (686776227/500000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (1515332597/1000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2521103/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1295151/8388608) := rpow_mid 32 (by norm_num) rp329 rp330 h1 h2
  have hx32 : (2171935/524288) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (2180577/524288) := imul_nn (2171935/524288) (2180577/524288) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8501/2048) (4321/524288) (by norm_num) hx32
  have hc32 : (-5394411741/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-5254707617/10000000000) := cos_encl2 _ (8501/2048) (isub (-5394411741/10000000000) (-5254707617/10000000000) (imul_py (-5324650099/10000000000) (-5324469259/10000000000) pt311.1 hd32.1 (by norm_num)) (imul_nx (-34880821/5000000000) (34880821/5000000000) pt311.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-8508404069/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6736279/8000000) := sin_encl2 _ (8501/2048) (iadd (-8508404069/10000000000) (-6736279/8000000) (imul_py (-2116130037/2500000000) (-8464232671/10000000000) pt311.2 hd32.1 (by norm_num)) (imul_nx (-43883921/10000000000) (43883921/10000000000) pt311.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-208216243/2500000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-3084461/39062500) := imul_px (-208216243/2500000000) (-3084461/39062500) hp32 hc32 (by norm_num)
  have hi32 : (-656823399/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-253064233/2000000000) := imul_px (-656823399/5000000000) (-253064233/2000000000) hp32 hs32 (by norm_num)
  have hS32 : (-17887205381/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-8546973789/2500000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (6210938871/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (2777600961/2000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have e1 := imul_nx (1936423749/1250000000) (16489767461/10000000000) hM hS32 (by norm_num)
  have e2 := imul_nn (7424012869/5000000000) (8332802883/5000000000) hT hI32 (by norm_num)
  have e3 := icmul (-208216243/78125000) (-24675688/9765625) (((32:ℕ)):ℝ) (by positivity) hr32 (by norm_num)
  have hPR : (1843868313/5000000000) ≤ PRe 32 σ t ∧ PRe 32 σ t ≤ (1577493743/2000000000) := iadd (1843868313/5000000000) (1577493743/2000000000) (iadd (3033941573/1000000000) (33155373227/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8585858583/2000000000) (-10216304607/2500000000) hT hS32 (by norm_num)
  have f2 := imul_py (-1280300443/2000000000) (-5628663351/10000000000) hM hI32 (by norm_num)
  have f3 := icmul (-656823399/156250000) (-253064233/62500000) (((32:ℕ)):ℝ) (by positivity) hi32 (by norm_num)
  have hPI : (797411929/2500000000) ≤ PIm 32 σ t ∧ PIm 32 σ t ≤ (7572981323/10000000000) := isub (797411929/2500000000) (7572981323/10000000000) (isub (-9325157391/2500000000) (-34463716213/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1843868313/5000000000)^2 ≤ PRe 32 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (797411929/2500000000)^2 ≤ PIm 32 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 32 σ t (69/128) (35/64) (6/5) (1295151/8388608) (1843868313/5000000000) (797411929/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp32.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (189/160) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  rcases le_total t (381/320) with g1 | g1
  · 
    rcases le_total σ (69/128) with g2 | g2
    · 
      rcases le_total t (759/640) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      rcases le_total t (759/640) with g4 | g4
      · 
        exact bx2 σ t g2 h2 h3 g4
      · 
        exact bx3 σ t g2 h2 g4 g1
  · 
    rcases le_total σ (69/128) with g5 | g5
    · 
      rcases le_total t (153/128) with g6 | g6
      · 
        exact bx4 σ t h1 g5 g1 g6
      · 
        exact bx5 σ t h1 g5 g6 h4
    · 
      rcases le_total t (153/128) with g7 | g7
      · 
        exact bx6 σ t g5 h2 g1 g7
      · 
        exact bx7 σ t g5 h2 g7 h4

theorem zeta_ne_zero_rect (s : ℂ) : (17/32) ≤ s.re → s.re ≤ (35/64) → (189/160) ≤ |s.im| → |s.im| ≤ (6/5) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c84
end EM

#print axioms EM.RB_T120_c84.zeta_ne_zero_rect
