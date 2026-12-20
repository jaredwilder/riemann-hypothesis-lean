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

namespace RB_T120_c86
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

theorem pt0 : ((7086572029/10000000000) ≤ Real.cos (401/512) ∧ Real.cos (401/512) ≤ (708657203/1000000000)) ∧ ((1763882381/2500000000) ≤ Real.sin (401/512) ∧ Real.sin (401/512) ≤ (282221181/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 37 64 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 36 64 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((809126903/2500000000) ≤ Real.cos (1271/1024) ∧ Real.cos (1271/1024) ≤ (3236507613/10000000000)) ∧ ((9461766139/10000000000) ≤ Real.sin (1271/1024) ∧ Real.sin (1271/1024) ≤ (473088307/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 37 64 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 36 64 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((24391693/5000000000) ≤ Real.cos (3207/2048) ∧ Real.cos (3207/2048) ≤ (48783387/10000000000)) ∧ ((624992563/625000000) ≤ Real.sin (3207/2048) ∧ Real.sin (3207/2048) ≤ (9999881009/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 37 64 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 36 64 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2450420341/10000000000) ≤ Real.cos (931/512) ∧ Real.cos (931/512) ≤ (-122521017/500000000)) ∧ ((1939024911/2000000000) ≤ Real.sin (931/512) ∧ Real.sin (931/512) ≤ (2423781139/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 37 64 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 36 64 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2188906539/5000000000) ≤ Real.cos (4145/2048) ∧ Real.cos (4145/2048) ≤ (-4377813077/10000000000)) ∧ ((1123851863/1250000000) ≤ Real.sin (4145/2048) ∧ Real.sin (4145/2048) ≤ (1798162981/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 37 64 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 36 64 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-5870790237/10000000000) ≤ Real.cos (2251/1024) ∧ Real.cos (2251/1024) ≤ (-1467697559/2500000000)) ∧ ((252978009/312500000) ≤ Real.sin (2251/1024) ∧ Real.sin (2251/1024) ≤ (8095296289/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 37 64 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 36 64 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7020874871/10000000000) ≤ Real.cos (4811/2048) ∧ Real.cos (4811/2048) ≤ (-702087487/1000000000)) ∧ ((890113371/1250000000) ≤ Real.sin (4811/2048) ∧ Real.sin (4811/2048) ≤ (7120906969/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 37 64 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 36 64 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-3951006109/5000000000) ≤ Real.cos (5083/2048) ∧ Real.cos (5083/2048) ≤ (-7902012217/10000000000)) ∧ ((3064237381/5000000000) ≤ Real.sin (5083/2048) ∧ Real.sin (5083/2048) ≤ (6128474763/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 37 64 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 36 64 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-4287210101/5000000000) ≤ Real.cos (5327/2048) ∧ Real.cos (5327/2048) ≤ (-8574420201/10000000000)) ∧ ((2572902943/5000000000) ≤ Real.sin (5327/2048) ∧ Real.sin (5327/2048) ≤ (5145805887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 37 64 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 36 64 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-9078753439/10000000000) ≤ Real.cos (1387/512) ∧ Real.cos (1387/512) ≤ (-4539376719/5000000000)) ∧ ((16376571/39062500) ≤ Real.sin (1387/512) ∧ Real.sin (1387/512) ≤ (4192402177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 37 64 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 36 64 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-2361466193/2500000000) ≤ Real.cos (5749/2048) ∧ Real.cos (5749/2048) ≤ (-9445864771/10000000000)) ∧ ((8206567/25000000) ≤ Real.sin (5749/2048) ∧ Real.sin (5749/2048) ≤ (3282626801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 37 64 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 36 64 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-970347567/1000000000) ≤ Real.cos (2967/1024) ∧ Real.cos (2967/1024) ≤ (-9703475669/10000000000)) ∧ ((604284697/2500000000) ≤ Real.sin (2967/1024) ∧ Real.sin (2967/1024) ≤ (2417138789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 37 64 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 36 64 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4936018993/5000000000) ≤ Real.cos (3053/1024) ∧ Real.cos (3053/1024) ≤ (-1974407597/2000000000)) ∧ ((9966479/62500000) ≤ Real.sin (3053/1024) ∧ Real.sin (3053/1024) ≤ (1594636641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 37 64 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 36 64 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-4982989647/5000000000) ≤ Real.cos (6265/2048) ∧ Real.cos (6265/2048) ≤ (-9965979293/10000000000)) ∧ ((824170321/10000000000) ≤ Real.sin (6265/2048) ∧ Real.sin (6265/2048) ≤ (412085161/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 37 64 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 36 64 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-2499892621/2500000000) ≤ Real.cos (6415/2048) ∧ Real.cos (6415/2048) ≤ (-9999570483/10000000000)) ∧ ((92683021/10000000000) ≤ Real.sin (6415/2048) ∧ Real.sin (6415/2048) ≤ (46341511/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (37/64) 37 64 (3377441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 36 64 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((3520821743/5000000000) ≤ Real.cos (1617/2048) ∧ Real.cos (1617/2048) ≤ (7041643487/10000000000)) ∧ ((3550185101/5000000000) ≤ Real.sin (1617/2048) ∧ Real.sin (1617/2048) ≤ (7100370203/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (73/128) 73 128 (2824741/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 72 128 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((3139319103/10000000000) ≤ Real.cos (2563/2048) ∧ Real.cos (2563/2048) ≤ (49051861/156250000)) ∧ ((949445499/1000000000) ≤ Real.sin (2563/2048) ∧ Real.sin (2563/2048) ≤ (9494454991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (73/128) 73 128 (8966265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 72 128 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-83051403/10000000000) ≤ Real.cos (1617/1024) ∧ Real.cos (1617/1024) ≤ (-41525701/5000000000)) ∧ ((9999655117/10000000000) ≤ Real.sin (1617/1024) ∧ Real.sin (1617/1024) ≤ (4999827559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (73/128) 73 128 (7609523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 72 128 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-324021349/1250000000) ≤ Real.cos (1877/1024) ∧ Real.cos (1877/1024) ≤ (-2592170791/10000000000)) ∧ ((4829095427/5000000000) ≤ Real.sin (1877/1024) ∧ Real.sin (1877/1024) ≤ (1931638171/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (73/128) 73 128 (3350105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 72 128 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-4530817939/10000000000) ≤ Real.cos (1045/512) ∧ Real.cos (1045/512) ≤ (-2265408969/5000000000)) ∧ ((1114336187/1250000000) ≤ Real.sin (1045/512) ∧ Real.sin (1045/512) ≤ (8914689497/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (73/128) 73 128 (3019259/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 72 128 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-6016077121/10000000000) ≤ Real.cos (4539/2048) ∧ Real.cos (4539/2048) ≤ (-18800241/31250000)) ∧ ((99848961/125000000) ≤ Real.sin (4539/2048) ∧ Real.sin (4539/2048) ≤ (7987916881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (73/128) 73 128 (5530313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 72 128 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-178965179/250000000) ≤ Real.cos (4851/2048) ∧ Real.cos (4851/2048) ≤ (-7158607159/10000000000)) ∧ ((3491215531/5000000000) ≤ Real.sin (4851/2048) ∧ Real.sin (4851/2048) ≤ (6982431063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (73/128) 73 128 (5124791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 72 128 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-8028935113/10000000000) ≤ Real.cos (2563/1024) ∧ Real.cos (2563/1024) ≤ (-1003616889/1250000000)) ∧ ((2980612393/5000000000) ≤ Real.sin (2563/1024) ∧ Real.sin (2563/1024) ≤ (5961224787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (73/128) 73 128 (2395925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 72 128 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 74 128 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((2:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (11298969/16777216) :=
  rpow_hi 2 (by norm_num) (73/128) 73 128 (11298969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 74 128 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((3:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4483135/8388608) :=
  rpow_hi 3 (by norm_num) (73/128) 73 128 (4483135/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 74 128 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((4:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (951191/2097152) :=
  rpow_hi 4 (by norm_num) (73/128) 73 128 (951191/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 74 128 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((5:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6700215/16777216) :=
  rpow_hi 5 (by norm_num) (73/128) 73 128 (6700215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 74 128 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((6:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6038523/16777216) :=
  rpow_hi 6 (by norm_num) (73/128) 73 128 (6038523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 74 128 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((7:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2765159/8388608) :=
  rpow_hi 7 (by norm_num) (73/128) 73 128 (2765159/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 74 128 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((8:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1281199/4194304) :=
  rpow_hi 8 (by norm_num) (73/128) 73 128 (1281199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 38 64 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 37 64 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 38 64 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 37 64 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 38 64 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 37 64 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 38 64 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 37 64 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 38 64 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 37 64 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 38 64 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 37 64 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 38 64 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 37 64 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 38 64 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 37 64 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (9/8) ≤ t) (h4 : t ≤ (363/320)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/8) ≤ t ∧ t ≤ (363/320) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (817669/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (824827/1048576) := imul_nn (817669/1048576) (824827/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (401/512) (3579/1048576) (by norm_num) hx2
  have hc2 : (1765612203/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7110653967/10000000000) := cos_encl2 _ (401/512) (isub (1765612203/2500000000) (7110653967/10000000000) (imul_nn (7086530749/10000000000) (708657203/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-24081937/10000000000) (24081937/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3515650267/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (884964677/1250000000) := sin_encl2 _ (401/512) (iadd (3515650267/5000000000) (884964677/1250000000) (imul_nn (282219537/400000000) (282221181/400000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-24187891/10000000000) (24187891/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1182666379/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4814822173/10000000000) := imul_nn (1182666379/2500000000) (4814822173/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4709801353/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4793874171/10000000000) := imul_nn (4709801353/10000000000) (4793874171/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3682666379/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14814822173/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4709801353/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4793874171/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1295975/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1307033/1048576) := imul_nn (1295975/1048576) (1307033/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1271/1024) (5529/1048576) (by norm_num) hx3
  have hc3 : (796643/2500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (410799779/1250000000) := cos_encl2 _ (1271/1024) (isub (796643/2500000) (410799779/1250000000) (imul_nn (3236462619/10000000000) (3236507613/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-49890619/10000000000) (49890619/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1180571117/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9478831809/10000000000) := sin_encl2 _ (1271/1024) (iadd (1180571117/1250000000) (9478831809/10000000000) (imul_nn (1892326921/2000000000) (473088307/500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-17065669/10000000000) (17065669/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (105528043/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (354298747/2000000000) := imul_nn (105528043/625000000) (354298747/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (5004333821/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (510945113/1000000000) := imul_nn (5004333821/10000000000) (510945113/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (4104778551/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4146578977/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4857067587/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9903325301/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (204375/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (206121/131072) := imul_nn (204375/131072) (206121/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3207/2048) (873/131072) (by norm_num) hx4
  have hc4 : (-17821519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (115387209/10000000000) := cos_encl2 _ (3207/2048) (isub (-17821519/10000000000) (115387209/10000000000) (imul_nn (48782303/10000000000) (48783387/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33301911/5000000000) (33301911/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9999334281/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000205929/10000000000) := sin_encl2 _ (3207/2048) (iadd (9999334281/10000000000) (10000205929/10000000000) (imul_nn (9999659201/10000000000) (9999881009/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-8123/250000000) (8123/250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-4085603/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (52905287/10000000000) := imul_px (-4085603/5000000000) (52905287/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4486472533/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2292558077/5000000000) := imul_nn (4486472533/10000000000) (2292558077/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8205471499/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3327844239/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14200607707/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2897688291/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (949285/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (957403/524288) := imul_nn (949285/524288) (957403/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (931/512) (4059/524288) (by norm_num) hx5
  have hc5 : (-2525479299/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1187643973/5000000000) := cos_encl2 _ (931/512) (isub (-2525479299/10000000000) (-1187643973/5000000000) (imul_py (-2450420341/10000000000) (-306293363/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37529479/5000000000) (37529479/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (387034521/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1942819107/2000000000) := sin_encl2 _ (931/512) (iadd (387034521/400000000) (1942819107/2000000000) (imul_nn (2423708501/2500000000) (2423781139/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-18970979/10000000000) (18970979/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1021347009/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3659183/39062500) := imul_px (-1021347009/10000000000) (-3659183/39062500) hp5 hc5 (by norm_num)
  have hi5 : (953976223/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1964273161/5000000000) := imul_nn (953976223/2500000000) (1964273161/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (15389595989/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15702470347/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18016512599/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18416987777/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (528305/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (532815/262144) := imul_nn (528305/262144) (532815/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4145/2048) (2255/262144) (by norm_num) hx6
  have hc6 : (-1113788337/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2150155417/5000000000) := cos_encl2 _ (4145/2048) (isub (-1113788337/2500000000) (-2150155417/5000000000) (imul_py (-2188906539/5000000000) (-136801597/312500000) pt12.1 hd6.1 (by norm_num)) (imul_px (-7734027/1000000000) (7734027/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1790564737/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9028473477/10000000000) := sin_encl2 _ (4145/2048) (iadd (1790564737/2000000000) (9028473477/10000000000) (imul_nn (8990482257/10000000000) (1798162981/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-9414643/2500000000) (9414643/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1626120659/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1526268499/10000000000) := imul_px (-1626120659/10000000000) (-1526268499/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (794385179/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1647685959/5000000000) := imul_nn (794385179/2500000000) (1647685959/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1376347533/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1772025231/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4238810663/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4342471939/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2295429/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2314619/1048576) := imul_nn (2295429/1048576) (2314619/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2251/1024) (9595/1048576) (by norm_num) hx7
  have hc7 : (-5944866287/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-14491171/25000000) := cos_encl2 _ (2251/1024) (isub (-5944866287/10000000000) (-14491171/25000000) (imul_py (-5870790237/10000000000) (-117410889/200000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-1481521/200000000) (1481521/200000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (321649467/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1629803397/2000000000) := sin_encl2 _ (2251/1024) (iadd (321649467/400000000) (1629803397/2000000000) (imul_nn (8094957371/10000000000) (8095296289/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6715087/1250000000) (6715087/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1989640729/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1881875921/10000000000) := imul_px (-1989640729/10000000000) (-1881875921/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (522132051/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2727330661/10000000000) := imul_nn (522132051/2000000000) (2727330661/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11773834601/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12294325927/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2380471357/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6109922589/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2453009/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2473455/1048576) := imul_nn (2453009/1048576) (2473455/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4811/2048) (10223/1048576) (by norm_num) hx8
  have hc8 : (-7090299531/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6951116539/10000000000) := cos_encl2 _ (4811/2048) (isub (-7090299531/10000000000) (-6951116539/10000000000) (imul_py (-7020874871/10000000000) (-7020541199/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-3471233/500000000) (3471233/500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7052119137/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (57514851/80000000) := sin_encl2 _ (4811/2048) (iadd (7052119137/10000000000) (57514851/80000000) (imul_nn (7120568543/10000000000) (7120906969/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-34224703/5000000000) (34224703/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1100643577/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2089081729/10000000000) := imul_px (-1100643577/5000000000) (-2089081729/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2119436951/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2790051/12500000) := imul_nn (2119436951/10000000000) (2790051/12500000) hp8 hs8 (by norm_num)
  have hS8 : (9572547447/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5102622099/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (25924150521/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6667932789/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (161965/65536) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (163347/65536) := imul_nn (161965/65536) (163347/65536) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5083/2048) (691/65536) (by norm_num) hx9
  have hc9 : (-7966629773/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7836955419/10000000000) := cos_encl2 _ (5083/2048) (isub (-7966629773/10000000000) (-7836955419/10000000000) (imul_py (-3951006109/5000000000) (-3950786487/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-12923511/2000000000) (12923511/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3022408341/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (776474023/1250000000) := sin_encl2 _ (5083/2048) (iadd (3022408341/5000000000) (776474023/1250000000) (imul_nn (6128134103/10000000000) (6128474763/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-83317421/10000000000) (83317421/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1157399837/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-550067123/2500000000) := imul_px (-1157399837/5000000000) (-550067123/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (33942313/200000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (9024553/50000000) := imul_nn (33942313/200000000) (9024553/50000000) hp9 hs9 (by norm_num)
  have hS9 : (7257747773/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4002487853/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (27621266171/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7119160439/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (678993/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (684719/262144) := imul_nn (678993/262144) (684719/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5327/2048) (2863/262144) (by norm_num) hx10
  have hc10 : (-863062001/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-425885451/500000000) := cos_encl2 _ (5327/2048) (isub (-863062001/1000000000) (-425885451/500000000) (imul_py (-4287210101/5000000000) (-2143477207/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-439061/78125000) (439061/78125000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5051853649/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5239451231/10000000000) := sin_encl2 _ (5327/2048) (iadd (5051853649/10000000000) (5239451231/10000000000) (imul_nn (5145498993/10000000000) (5145805887/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-2926417/312500000) (2926417/312500000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2363427077/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-225007793/1000000000) := imul_px (-2363427077/10000000000) (-225007793/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1334521333/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1434782309/10000000000) := imul_nn (1334521333/10000000000) (1434782309/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (611790087/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (359681111/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1809736719/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (5982284813/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (22099/8192) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (22285/8192) := imul_nn (22099/8192) (22285/8192) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1387/512) (93/8192) (by norm_num) hx11
  have hc11 : (-9126347849/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1128821749/1250000000) := cos_encl2 _ (1387/512) (isub (-9126347849/10000000000) (-1128821749/1250000000) (imul_py (-9078753439/10000000000) (-4539084201/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4759441/1000000000) (4759441/1000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (4089065113/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4295469081/10000000000) := sin_encl2 _ (1387/512) (iadd (4089065113/10000000000) (4295469081/10000000000) (imul_nn (4192132017/10000000000) (4192402177/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-12883363/1250000000) (12883363/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2368721057/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2257667181/10000000000) := imul_px (-2368721057/10000000000) (-2257667181/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (511138501/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (557439199/5000000000) := imul_nn (511138501/5000000000) (557439199/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2525599639/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (699446119/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (14989032253/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31026302463/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2931233/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2955743/1048576) := imul_nn (2931233/1048576) (2955743/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5749/2048) (12255/1048576) (by norm_num) hx12
  have hc12 : (-9484229747/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4703427339/5000000000) := cos_encl2 _ (5749/2048) (isub (-9484229747/10000000000) (-4703427339/5000000000) (imul_py (-2361466193/2500000000) (-9445219653/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-1534599/400000000) (1534599/400000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (3172006153/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (424127907/1250000000) := sin_encl2 _ (5749/2048) (iadd (3172006153/10000000000) (424127907/1250000000) (imul_nn (205150163/625000000) (3282626801/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-22079291/2000000000) (22079291/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-46880571/200000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1118182069/5000000000) := imul_px (-46880571/200000000) (-1118182069/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (150821099/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (209646529/2500000000) := imul_nn (150821099/2000000000) (209646529/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (181571089/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1260866457/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (30732170001/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (31864888579/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (378183/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (381369/131072) := imul_nn (378183/131072) (381369/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2967/1024) (1593/131072) (by norm_num) hx13
  have hc13 : (-973285267/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1934676403/2000000000) := cos_encl2 _ (2967/1024) (isub (-973285267/1000000000) (-1934676403/2000000000) (imul_py (-970347567/1000000000) (-1940551803/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-29377/10000000) (29377/10000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2299027859/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2535071199/10000000000) := sin_encl2 _ (2967/1024) (iadd (2299027859/10000000000) (2535071199/10000000000) (imul_nn (2416960269/10000000000) (2417138789/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11793241/1000000000) (11793241/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2299573661/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2195733157/10000000000) := imul_px (-2299573661/10000000000) (-2195733157/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (13046243/250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (119791867/2000000000) := imul_nn (13046243/250000000) (119791867/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-529500643/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-9348667/100000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (31254019721/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16231923957/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1556579/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1569693/524288) := imul_nn (1556579/524288) (1569693/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3053/1024) (6557/524288) (by norm_num) hx14
  have hc14 : (-4945990643/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9851322631/10000000000) := cos_encl2 _ (3053/1024) (isub (-4945990643/5000000000) (-9851322631/10000000000) (imul_py (-4936018993/5000000000) (-9871265931/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-199433/100000000) (199433/100000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (735523717/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (107381321/625000000) := sin_encl2 _ (3053/1024) (iadd (735523717/5000000000) (107381321/625000000) (imul_nn (1594511929/10000000000) (1594636641/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-24692899/2000000000) (24692899/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-89669877/400000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2142342961/10000000000) := imul_px (-89669877/400000000) (-2142342961/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (79976269/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (194680309/5000000000) := imul_nn (79976269/2500000000) (194680309/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4359749497/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3077209661/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (31573924797/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8213302133/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (199637/65536) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (201323/65536) := imul_nn (199637/65536) (201323/65536) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6265/2048) (843/65536) (by norm_num) hx15
  have hc15 : (-9976580729/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1244319171/1250000000) := cos_encl2 _ (6265/2048) (isub (-9976580729/10000000000) (-1244319171/1250000000) (imul_py (-4982989647/5000000000) (-9965154803/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2120287/2000000000) (2120287/2000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (347954079/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (952364301/10000000000) := sin_encl2 _ (6265/2048) (iadd (347954079/5000000000) (952364301/10000000000) (imul_nn (824102137/10000000000) (412085161/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-128193979/10000000000) (128193979/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-543714271/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-416029113/2000000000) := imul_px (-543714271/2500000000) (-416029113/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (145419911/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (207611837/10000000000) := imul_nn (145419911/10000000000) (207611837/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-6534606581/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2578677613/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (7929836177/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (33060820369/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1635339/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1649141/524288) := imul_nn (1635339/524288) (1649141/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6415/2048) (6901/524288) (by norm_num) hx16
  have hc16 : (-2000158087/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9997484297/10000000000) := cos_encl2 _ (6415/2048) (isub (-2000158087/2000000000) (-9997484297/10000000000) (imul_py (-2499892621/2500000000) (-1249838031/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-1219951/10000000000) (1219951/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-9736371/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (112151749/5000000000) := sin_encl2 _ (6415/2048) (iadd (-9736371/2500000000) (112151749/5000000000) (imul_nn (5792187/625000000) (46341511/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-32905119/2500000000) (32905119/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2102408877/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2012605271/10000000000) := imul_px (-2102408877/10000000000) (-2012605271/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-4093643/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1178851/250000000) := imul_px (-4093643/5000000000) (1178851/250000000) hp16 hs16 (by norm_num)
  have hS16 : (-4318507729/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-7169960497/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15855578711/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (33107974409/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (756206771/2500000000) (3778694263/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (35675052099/10000000000) (37556858471/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-2102408877/625000000) (-2012605271/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (5061337151/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (4566934199/5000000000) := iadd (5061337151/10000000000) (4566934199/5000000000) (iadd (38699879183/10000000000) (20667776367/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9797614411/10000000000) (-8066205559/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-3621184701/2500000000) (-13378144537/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (-4093643/312500000) (1178851/15625000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (1413032743/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (6549529821/10000000000) := isub (1413032743/5000000000) (6549529821/10000000000) (isub (1790265063/5000000000) (1283706649/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5061337151/10000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1413032743/5000000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (9/16) (37/64) (363/320) (1763489/8388608) (5061337151/10000000000) (1413032743/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (363/320) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (363/320) ≤ t ∧ t ≤ (183/160) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp46 rp47 h1 h2
  have hx2 : (824483/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (831325/1048576) := imul_nn (824483/1048576) (831325/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1617/2048) (3421/1048576) (by norm_num) hx2
  have hc2 : (7018440911/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3532404293/5000000000) := cos_encl2 _ (1617/2048) (isub (7018440911/10000000000) (3532404293/5000000000) (imul_nn (704160601/1000000000) (7041643487/10000000000) pt45.1 hd2.1 (by norm_num)) (imul_px (-23165099/10000000000) (23165099/10000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7077358911/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1424668741/2000000000) := sin_encl2 _ (1617/2048) (iadd (7077358911/10000000000) (1424668741/2000000000) (imul_nn (7100332413/10000000000) (7100370203/10000000000) pt45.2 hd2.1 (by norm_num)) (imul_px (-11486751/5000000000) (11486751/5000000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2363357281/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2391889493/5000000000) := imul_nn (2363357281/5000000000) (2391889493/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4766394111/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1205853687/2500000000) := imul_nn (4766394111/10000000000) (1205853687/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (7363357281/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7391889493/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4766394111/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1205853687/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp49 rp50 h1 h2
  have hx3 : (1306775/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1317737/1048576) := imul_nn (1306775/1048576) (1317737/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2563/2048) (5481/1048576) (by norm_num) hx3
  have hc3 : (617929571/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (637789493/2000000000) := cos_encl2 _ (2563/2048) (isub (617929571/2000000000) (637789493/2000000000) (imul_nn (392409527/1250000000) (49051861/156250000) pt48.1 hd3.1 (by norm_num)) (imul_px (-49628361/10000000000) (49628361/10000000000) pt48.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9477915783/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2377716123/2500000000) := sin_encl2 _ (2563/2048) (iadd (9477915783/10000000000) (2377716123/2500000000) (imul_nn (2373581321/2500000000) (9494454991/10000000000) pt48.2 hd3.1 (by norm_num)) (imul_px (-16409501/10000000000) (16409501/10000000000) pt48.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1651203717/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (859482031/5000000000) := imul_nn (1651203717/10000000000) (859482031/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5065292391/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1025343593/2000000000) := imul_nn (5065292391/10000000000) (1025343593/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (16377918279/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2062842881/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4915843251/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9950132713/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4 : (1648967/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1662649/1048576) := imul_nn (1648967/1048576) (1662649/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1617/1024) (6841/1048576) (by norm_num) hx4
  have hc4 : (-148290013/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1113189/625000000) := cos_encl2 _ (1617/1024) (isub (-148290013/10000000000) (-1113189/625000000) (imul_py (-83051403/10000000000) (-41524817/5000000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-6523861/1000000000) (6523861/1000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (999890047/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000196953/10000000000) := sin_encl2 _ (1617/1024) (iadd (999890047/1000000000) (10000196953/10000000000) (imul_nn (1999888461/2000000000) (4999827559/5000000000) pt51.2 hd4.1 (by norm_num)) (imul_nx (-108367/2000000000) (108367/2000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-33995647/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-8078419/10000000000) := imul_px (-33995647/5000000000) (-8078419/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4535130447/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2292556019/5000000000) := imul_nn (4535130447/10000000000) (2292556019/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3261985397/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16494664629/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14366816949/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14535244751/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp55 rp56 h1 h2
  have hx5 : (956941/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (965107/524288) := imul_nn (956941/524288) (965107/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1877/1024) (4083/524288) (by norm_num) hx5
  have hc5 : (-2667385929/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-314609631/1250000000) := cos_encl2 _ (1877/1024) (isub (-2667385929/10000000000) (-314609631/1250000000) (imul_py (-324021349/1250000000) (-518418437/2000000000) pt54.1 hd5.1 (by norm_num)) (imul_px (-75215137/10000000000) (75215137/10000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2409427729/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2419594479/2500000000) := sin_encl2 _ (1877/1024) (iadd (2409427729/2500000000) (2419594479/2500000000) (imul_nn (9657897977/10000000000) (1931638171/2000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-20187061/10000000000) (20187061/10000000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-269684119/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1005149171/10000000000) := imul_px (-269684119/2500000000) (-1005149171/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3848951283/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1957050753/5000000000) := imul_nn (3848951283/10000000000) (1957050753/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (15231190509/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7744757729/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2276971029/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18449346257/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp58 rp59 h1 h2
  have hx6 : (2131259/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2149061/1048576) := imul_nn (2131259/1048576) (2149061/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1045/512) (8901/1048576) (by norm_num) hx6
  have hc6 : (-287905729/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4454980973/10000000000) := cos_encl2 _ (1045/512) (isub (-287905729/625000000) (-4454980973/10000000000) (imul_py (-4530817939/10000000000) (-2265327349/5000000000) pt57.1 hd6.1 (by norm_num)) (imul_px (-3026949/400000000) (3026949/400000000) pt57.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (110948847/125000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (279785939/312500000) := sin_encl2 _ (1045/512) (iadd (110948847/125000000) (279785939/312500000) (imul_nn (8914368311/10000000000) (8914689497/10000000000) pt57.2 hd6.1 (by norm_num)) (imul_nx (-38460551/10000000000) (38460551/10000000000) pt57.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-840679397/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-64138133/400000000) := imul_px (-840679397/5000000000) (-64138133/400000000) hp6 hc6 (by norm_num)
  have hi6 : (1597324871/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3267879041/10000000000) := imul_nn (1597324871/5000000000) (3267879041/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2709966343/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13886062133/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10705208987/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10858612649/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp61 rp62 h1 h2
  have hx7 : (578547/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (583437/262144) := imul_nn (578547/262144) (583437/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4539/2048) (2445/262144) (by norm_num) hx7
  have hc7 : (-3045289951/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-742664083/1250000000) := cos_encl2 _ (4539/2048) (isub (-3045289951/5000000000) (-742664083/1250000000) (imul_py (-6016077121/10000000000) (-1203163089/2000000000) pt60.1 hd7.1 (by norm_num)) (imul_px (-74502781/10000000000) (74502781/10000000000) pt60.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3965728939/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8044028441/10000000000) := sin_encl2 _ (4539/2048) (iadd (3965728939/5000000000) (8044028441/10000000000) (imul_nn (3993784719/5000000000) (7987916881/10000000000) pt60.2 hd7.1 (by norm_num)) (imul_nx (-1402789/250000000) (1402789/250000000) pt60.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1019204239/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1958448807/10000000000) := imul_px (-1019204239/5000000000) (-1958448807/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1307232517/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2692192867/10000000000) := imul_nn (1307232517/5000000000) (2692192867/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11511423237/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5963806663/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (375388797/156250000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4881883633/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp64 rp65 h1 h2
  have hx8 : (1236725/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1246987/524288) := imul_nn (1236725/524288) (1246987/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4851/2048) (5131/524288) (by norm_num) hx8
  have hc8 : (-7226941461/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-177248251/250000000) := cos_encl2 _ (4851/2048) (isub (-7226941461/10000000000) (-177248251/250000000) (imul_py (-178965179/250000000) (-7158264341/10000000000) pt63.1 hd8.1 (by norm_num)) (imul_px (-68334301/10000000000) (68334301/10000000000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3456019107/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (705248953/1000000000) := sin_encl2 _ (4851/2048) (iadd (3456019107/5000000000) (705248953/1000000000) (imul_nn (6982096681/10000000000) (6982431063/10000000000) pt63.2 hd8.1 (by norm_num)) (imul_nx (-70058467/10000000000) (70058467/10000000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2243709639/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-108284979/500000000) := imul_px (-2243709639/10000000000) (-108284979/500000000) hp8 hc8 (by norm_num)
  have hi8 : (263920063/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2189548487/10000000000) := imul_nn (263920063/1250000000) (2189548487/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4633856799/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4880956873/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3267030439/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6649741663/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp67 rp68 h1 h2
  have hx9 : (2613551/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2635473/1048576) := imul_nn (2613551/1048576) (2635473/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2563/1024) (10961/1048576) (by norm_num) hx9
  have hc9 : (-8091249133/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7966182431/10000000000) := cos_encl2 _ (2563/1024) (isub (-8091249133/10000000000) (-7966182431/10000000000) (imul_py (-8028935113/10000000000) (-8028496451/10000000000) pt66.1 hd9.1 (by norm_num)) (imul_px (-3115701/500000000) (3115701/500000000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1175394167/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3022576523/5000000000) := sin_encl2 _ (2563/1024) (iadd (1175394167/2000000000) (3022576523/5000000000) (imul_nn (2980449547/5000000000) (5961224787/10000000000) pt66.2 hd9.1 (by norm_num)) (imul_nx (-83928259/10000000000) (83928259/10000000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2351009321/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-7110229/31250000) := imul_px (-2351009321/10000000000) (-7110229/31250000) hp9 hc9 (by norm_num)
  have hi9 : (83927997/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1756491603/10000000000) := imul_nn (83927997/500000000) (1756491603/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6916704277/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3743320233/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6953700863/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5671091651/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-818851301/2500000000) (-2972021369/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (6310483533/2000000000) (1621577769/500000000) hT hI9 (by norm_num)
  have e3 := icmul (-21159083889/10000000000) (-63992061/31250000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (1779482143/2500000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (8982074491/10000000000) := iadd (1779482143/2500000000) (8982074491/10000000000) (iadd (28277012461/10000000000) (29459534011/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3923068207/5000000000) (8562845033/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-12405512987/10000000000) (-5975836679/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (755351973/500000000) (15808424427/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (797877069/2000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (36633241/62500000) := isub (797877069/2000000000) (36633241/62500000) (isub (4949452443/2500000000) (1048417901/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1779482143/2500000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (797877069/2000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (9/16) (73/128) (183/160) (4874821/16777216) (1779482143/2500000000) (797877069/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (363/320) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (363/320) ≤ t ∧ t ≤ (183/160) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp69 rp70 h1 h2
  have hx2 : (824483/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (831325/1048576) := imul_nn (824483/1048576) (831325/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1617/2048) (3421/1048576) (by norm_num) hx2
  have hc2 : (7018440911/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3532404293/5000000000) := cos_encl2 _ (1617/2048) (isub (7018440911/10000000000) (3532404293/5000000000) (imul_nn (704160601/1000000000) (7041643487/10000000000) pt45.1 hd2.1 (by norm_num)) (imul_px (-23165099/10000000000) (23165099/10000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7077358911/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1424668741/2000000000) := sin_encl2 _ (1617/2048) (iadd (7077358911/10000000000) (1424668741/2000000000) (imul_nn (7100332413/10000000000) (7100370203/10000000000) pt45.2 hd2.1 (by norm_num)) (imul_px (-11486751/5000000000) (11486751/5000000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (940237509/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4757943941/10000000000) := imul_nn (940237509/2000000000) (4757943941/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4740652801/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (299835353/625000000) := imul_nn (4740652801/10000000000) (299835353/625000000) hp2 hs2 (by norm_num)
  have hS2 : (2940237509/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14757943941/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4740652801/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (299835353/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp71 rp72 h1 h2
  have hx3 : (1306775/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1317737/1048576) := imul_nn (1306775/1048576) (1317737/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2563/2048) (5481/1048576) (by norm_num) hx3
  have hc3 : (617929571/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (637789493/2000000000) := cos_encl2 _ (2563/2048) (isub (617929571/2000000000) (637789493/2000000000) (imul_nn (392409527/1250000000) (49051861/156250000) pt48.1 hd3.1 (by norm_num)) (imul_px (-49628361/10000000000) (49628361/10000000000) pt48.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9477915783/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2377716123/2500000000) := sin_encl2 _ (2563/2048) (iadd (9477915783/10000000000) (2377716123/2500000000) (imul_nn (2373581321/2500000000) (9494454991/10000000000) pt48.2 hd3.1 (by norm_num)) (imul_px (-16409501/10000000000) (16409501/10000000000) pt48.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (818546053/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (852136731/5000000000) := imul_nn (818546053/5000000000) (852136731/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5022003103/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5082904039/10000000000) := imul_nn (5022003103/10000000000) (5082904039/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16338279651/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16462217403/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (305082997/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9880269687/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp73 rp74 h1 h2
  have hx4 : (1648967/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1662649/1048576) := imul_nn (1648967/1048576) (1662649/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1617/1024) (6841/1048576) (by norm_num) hx4
  have hc4 : (-148290013/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1113189/625000000) := cos_encl2 _ (1617/1024) (isub (-148290013/10000000000) (-1113189/625000000) (imul_py (-83051403/10000000000) (-41524817/5000000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-6523861/1000000000) (6523861/1000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (999890047/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000196953/10000000000) := sin_encl2 _ (1617/1024) (iadd (999890047/1000000000) (10000196953/10000000000) (imul_nn (1999888461/2000000000) (4999827559/5000000000) pt51.2 hd4.1 (by norm_num)) (imul_nx (-108367/2000000000) (108367/2000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-13451779/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-3995699/5000000000) := imul_px (-13451779/2000000000) (-3995699/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4486277891/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (907144293/2000000000) := imul_nn (4486277891/10000000000) (907144293/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (4067755189/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3290845201/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2849786759/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (900999447/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp75 rp76 h1 h2
  have hx5 : (956941/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (965107/524288) := imul_nn (956941/524288) (965107/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1877/1024) (4083/524288) (by norm_num) hx5
  have hc5 : (-2667385929/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-314609631/1250000000) := cos_encl2 _ (1877/1024) (isub (-2667385929/10000000000) (-314609631/1250000000) (imul_py (-324021349/1250000000) (-518418437/2000000000) pt54.1 hd5.1 (by norm_num)) (imul_px (-75215137/10000000000) (75215137/10000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2409427729/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2419594479/2500000000) := sin_encl2 _ (1877/1024) (iadd (2409427729/2500000000) (2419594479/2500000000) (imul_nn (9657897977/10000000000) (1931638171/2000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-20187061/10000000000) (20187061/10000000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1065257741/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-992589851/10000000000) := imul_px (-1065257741/10000000000) (-992589851/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (950214677/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3865195089/10000000000) := imul_nn (950214677/2500000000) (3865195089/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3041152603/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7730818077/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18049792503/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18281186241/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp77 rp78 h1 h2
  have hx6 : (2131259/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2149061/1048576) := imul_nn (2131259/1048576) (2149061/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1045/512) (8901/1048576) (by norm_num) hx6
  have hc6 : (-287905729/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4454980973/10000000000) := cos_encl2 _ (1045/512) (isub (-287905729/625000000) (-4454980973/10000000000) (imul_py (-4530817939/10000000000) (-2265327349/5000000000) pt57.1 hd6.1 (by norm_num)) (imul_px (-3026949/400000000) (3026949/400000000) pt57.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (110948847/125000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (279785939/312500000) := sin_encl2 _ (1045/512) (iadd (110948847/125000000) (279785939/312500000) (imul_nn (8914368311/10000000000) (8914689497/10000000000) pt57.2 hd6.1 (by norm_num)) (imul_nx (-38460551/10000000000) (38460551/10000000000) pt57.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1657986991/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1581164103/10000000000) := imul_px (-1657986991/10000000000) (-1581164103/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3150241677/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3222453743/10000000000) := imul_nn (3150241677/10000000000) (3222453743/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1693472003/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13880472051/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1060001709/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1343977499/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp79 rp80 h1 h2
  have hx7 : (578547/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (583437/262144) := imul_nn (578547/262144) (583437/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4539/2048) (2445/262144) (by norm_num) hx7
  have hc7 : (-3045289951/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-742664083/1250000000) := cos_encl2 _ (4539/2048) (isub (-3045289951/5000000000) (-742664083/1250000000) (imul_py (-6016077121/10000000000) (-1203163089/2000000000) pt60.1 hd7.1 (by norm_num)) (imul_px (-74502781/10000000000) (74502781/10000000000) pt60.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3965728939/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8044028441/10000000000) := sin_encl2 _ (4539/2048) (iadd (3965728939/5000000000) (8044028441/10000000000) (imul_nn (3993784719/5000000000) (7987916881/10000000000) pt60.2 hd7.1 (by norm_num)) (imul_nx (-1402789/250000000) (1402789/250000000) pt60.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-501913483/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-964450461/5000000000) := imul_px (-501913483/2500000000) (-964450461/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (103000783/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2651574331/10000000000) := imul_nn (103000783/400000000) (2651574331/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2885030523/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11951571129/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4755010751/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4831042863/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp81 rp82 h1 h2
  have hx8 : (1236725/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1246987/524288) := imul_nn (1236725/524288) (1246987/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4851/2048) (5131/524288) (by norm_num) hx8
  have hc8 : (-7226941461/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-177248251/250000000) := cos_encl2 _ (4851/2048) (isub (-7226941461/10000000000) (-177248251/250000000) (imul_py (-178965179/250000000) (-7158264341/10000000000) pt63.1 hd8.1 (by norm_num)) (imul_px (-68334301/10000000000) (68334301/10000000000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3456019107/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (705248953/1000000000) := sin_encl2 _ (4851/2048) (iadd (3456019107/5000000000) (705248953/1000000000) (imul_nn (6982096681/10000000000) (6982431063/10000000000) pt63.2 hd8.1 (by norm_num)) (imul_nx (-70058467/10000000000) (70058467/10000000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-551888357/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1065400301/5000000000) := imul_px (-551888357/2500000000) (-1065400301/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (129833573/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (430853011/2000000000) := imul_nn (129833573/625000000) (430853011/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (1166571083/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9820770527/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (25852390923/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2630947937/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-65935349/156250000) (-787435481/2000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (29326305953/10000000000) (3009146703/1000000000) hT hI8 (by norm_num)
  have e3 := icmul (-551888357/312500000) (-1065400301/625000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7446016193/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9107884809/10000000000) := iadd (7446016193/10000000000) (9107884809/10000000000) (iadd (25106443617/10000000000) (209234317/80000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5293316289/5000000000) (11232506291/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-11304854417/10000000000) (-545323871/500000000) hM hI8 (by norm_num)
  have f3 := icmul (129833573/78125000) (430853011/250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (2129494779/5000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (1479665841/2500000000) := isub (2129494779/5000000000) (1479665841/2500000000) (isub (10746554999/5000000000) (5634340177/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7446016193/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2129494779/5000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (73/128) (37/64) (183/160) (1281199/4194304) (7446016193/10000000000) (2129494779/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (9/8) ≤ t) (h4 : t ≤ (363/320)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/8) ≤ t ∧ t ≤ (363/320) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp83 rp84 h1 h2
  have hx2 : (817669/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (824827/1048576) := imul_nn (817669/1048576) (824827/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (401/512) (3579/1048576) (by norm_num) hx2
  have hc2 : (1765612203/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7110653967/10000000000) := cos_encl2 _ (401/512) (isub (1765612203/2500000000) (7110653967/10000000000) (imul_nn (7086530749/10000000000) (708657203/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-24081937/10000000000) (24081937/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3515650267/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (884964677/1250000000) := sin_encl2 _ (401/512) (iadd (3515650267/5000000000) (884964677/1250000000) (imul_nn (282219537/400000000) (282221181/400000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-24187891/10000000000) (24187891/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2339853419/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1190739267/2500000000) := imul_nn (2339853419/5000000000) (1190739267/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4659067423/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2371117359/5000000000) := imul_nn (4659067423/10000000000) (2371117359/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7339853419/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3690739267/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4659067423/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2371117359/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp85 rp86 h1 h2
  have hx3 : (1295975/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1307033/1048576) := imul_nn (1295975/1048576) (1307033/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1271/1024) (5529/1048576) (by norm_num) hx3
  have hc3 : (796643/2500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (410799779/1250000000) := cos_encl2 _ (1271/1024) (isub (796643/2500000) (410799779/1250000000) (imul_nn (3236462619/10000000000) (3236507613/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-49890619/10000000000) (49890619/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1180571117/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9478831809/10000000000) := sin_encl2 _ (1271/1024) (iadd (1180571117/1250000000) (9478831809/10000000000) (imul_nn (1892326921/2000000000) (473088307/500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-17065669/10000000000) (17065669/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1659712549/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1741343961/10000000000) := imul_nn (1659712549/10000000000) (1741343961/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4919163787/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2511245649/5000000000) := imul_nn (4919163787/10000000000) (2511245649/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (16339419387/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16504301029/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (957823121/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (38143461/39062500) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp87 rp88 h1 h2
  have hx4 : (204375/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (206121/131072) := imul_nn (204375/131072) (206121/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3207/2048) (873/131072) (by norm_num) hx4
  have hc4 : (-17821519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (115387209/10000000000) := cos_encl2 _ (3207/2048) (isub (-17821519/10000000000) (115387209/10000000000) (imul_nn (48782303/10000000000) (48783387/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33301911/5000000000) (33301911/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9999334281/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000205929/10000000000) := sin_encl2 _ (3207/2048) (iadd (9999334281/10000000000) (10000205929/10000000000) (imul_nn (9999659201/10000000000) (9999881009/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-8123/250000000) (8123/250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-3998057/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (12942909/2500000000) := imul_px (-3998057/5000000000) (12942909/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4390336641/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2243433301/5000000000) := imul_nn (4390336641/10000000000) (2243433301/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (16331423273/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3311214533/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13968567851/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7125796309/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp89 rp90 h1 h2
  have hx5 : (949285/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (957403/524288) := imul_nn (949285/524288) (957403/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (931/512) (4059/524288) (by norm_num) hx5
  have hc5 : (-2525479299/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1187643973/5000000000) := cos_encl2 _ (931/512) (isub (-2525479299/10000000000) (-1187643973/5000000000) (imul_py (-2450420341/10000000000) (-306293363/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37529479/5000000000) (37529479/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (387034521/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1942819107/2000000000) := sin_encl2 _ (931/512) (iadd (387034521/400000000) (1942819107/2000000000) (imul_nn (2423708501/2500000000) (2423781139/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-18970979/10000000000) (18970979/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-199196621/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-57092973/625000000) := imul_px (-199196621/2000000000) (-57092973/625000000) hp5 hc5 (by norm_num)
  have hi5 : (1860570337/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3830985681/10000000000) := imul_nn (1860570337/5000000000) (3830985681/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1916930021/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15642585097/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (707588341/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18082578299/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp91 rp92 h1 h2
  have hx6 : (528305/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (532815/262144) := imul_nn (528305/262144) (532815/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4145/2048) (2255/262144) (by norm_num) hx6
  have hc6 : (-1113788337/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2150155417/5000000000) := cos_encl2 _ (4145/2048) (isub (-1113788337/2500000000) (-2150155417/5000000000) (imul_py (-2188906539/5000000000) (-136801597/312500000) pt12.1 hd6.1 (by norm_num)) (imul_px (-7734027/1000000000) (7734027/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1790564737/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9028473477/10000000000) := sin_encl2 _ (4145/2048) (iadd (1790564737/2000000000) (9028473477/10000000000) (imul_nn (8990482257/10000000000) (1798162981/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-9414643/2500000000) (9414643/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1581226611/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-371032883/2500000000) := imul_px (-1581226611/10000000000) (-371032883/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (30898157/100000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (320439307/1000000000) := imul_nn (30898157/100000000) (320439307/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (13754213557/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2831690713/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (831180969/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21286971369/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp93 rp94 h1 h2
  have hx7 : (2295429/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2314619/1048576) := imul_nn (2295429/1048576) (2314619/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2251/1024) (9595/1048576) (by norm_num) hx7
  have hc7 : (-5944866287/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-14491171/25000000) := cos_encl2 _ (2251/1024) (isub (-5944866287/10000000000) (-14491171/25000000) (imul_py (-5870790237/10000000000) (-117410889/200000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-1481521/200000000) (1481521/200000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (321649467/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1629803397/2000000000) := sin_encl2 _ (2251/1024) (iadd (321649467/400000000) (1629803397/2000000000) (imul_nn (8094957371/10000000000) (8095296289/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6715087/1250000000) (6715087/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-193005641/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1825518887/10000000000) := imul_px (-193005641/1000000000) (-1825518887/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (810393/3200000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1322827269/5000000000) := imul_nn (810393/3200000) (1322827269/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (11824157147/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6166467339/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (466240047/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (23932625907/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp95 rp96 h1 h2
  have hx8 : (2453009/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2473455/1048576) := imul_nn (2453009/1048576) (2473455/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4811/2048) (10223/1048576) (by norm_num) hx8
  have hc8 : (-7090299531/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6951116539/10000000000) := cos_encl2 _ (4811/2048) (isub (-7090299531/10000000000) (-6951116539/10000000000) (imul_py (-7020874871/10000000000) (-7020541199/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-3471233/500000000) (3471233/500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7052119137/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (57514851/80000000) := sin_encl2 _ (4811/2048) (iadd (7052119137/10000000000) (57514851/80000000) (imul_nn (7120568543/10000000000) (7120906969/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-34224703/5000000000) (34224703/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2130913763/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-404459121/2000000000) := imul_px (-2130913763/10000000000) (-404459121/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (2051680397/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2160684239/10000000000) := imul_nn (2051680397/10000000000) (2160684239/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1211655423/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10310639073/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (25363682747/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13046655073/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-4349800859/10000000000) (-984470031/2500000000) hM hS8 (by norm_num)
  have e2 := imul_nn (2853414309/1000000000) (29599598697/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-2130913763/1250000000) (-404459121/250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7137032127/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9483353733/10000000000) := iadd (7137032127/10000000000) (9483353733/10000000000) (iadd (24184342231/10000000000) (25661718573/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10904898807/10000000000) (11696131199/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-5504057609/5000000000) (-2060799223/2000000000) hM hI8 (by norm_num)
  have f3 := icmul (2051680397/1250000000) (2160684239/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (392342101/1000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (6290803241/10000000000) := isub (392342101/1000000000) (6290803241/10000000000) (isub (10604447461/5000000000) (22704246417/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7137032127/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (392342101/1000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (37/64) (19/32) (363/320) (5042213/16777216) (7137032127/10000000000) (392342101/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (363/320) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (363/320) ≤ t ∧ t ≤ (183/160) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp83 rp84 h1 h2
  have hx2 : (824483/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (831325/1048576) := imul_nn (824483/1048576) (831325/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1617/2048) (3421/1048576) (by norm_num) hx2
  have hc2 : (7018440911/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3532404293/5000000000) := cos_encl2 _ (1617/2048) (isub (7018440911/10000000000) (3532404293/5000000000) (imul_nn (704160601/1000000000) (7041643487/10000000000) pt45.1 hd2.1 (by norm_num)) (imul_px (-23165099/10000000000) (23165099/10000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7077358911/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1424668741/2000000000) := sin_encl2 _ (1617/2048) (iadd (7077358911/10000000000) (1424668741/2000000000) (imul_nn (7100332413/10000000000) (7100370203/10000000000) pt45.2 hd2.1 (by norm_num)) (imul_px (-11486751/5000000000) (11486751/5000000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1162636601/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2366124139/5000000000) := imul_nn (1162636601/2500000000) (2366124139/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4689586541/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (954291417/2000000000) := imul_nn (4689586541/10000000000) (954291417/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3662636601/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7366124139/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4689586541/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (954291417/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp85 rp86 h1 h2
  have hx3 : (1306775/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1317737/1048576) := imul_nn (1306775/1048576) (1317737/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2563/2048) (5481/1048576) (by norm_num) hx3
  have hc3 : (617929571/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (637789493/2000000000) := cos_encl2 _ (2563/2048) (isub (617929571/2000000000) (637789493/2000000000) (imul_nn (392409527/1250000000) (49051861/156250000) pt48.1 hd3.1 (by norm_num)) (imul_px (-49628361/10000000000) (49628361/10000000000) pt48.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9477915783/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2377716123/2500000000) := sin_encl2 _ (2563/2048) (iadd (9477915783/10000000000) (2377716123/2500000000) (imul_nn (2373581321/2500000000) (9494454991/10000000000) pt48.2 hd3.1 (by norm_num)) (imul_px (-16409501/10000000000) (16409501/10000000000) pt48.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (804615009/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (211213539/1250000000) := imul_nn (804615009/5000000000) (211213539/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (4936532351/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2519732131/5000000000) := imul_nn (4936532351/10000000000) (2519732131/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8129888211/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1642195659/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2406529723/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9810921347/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp87 rp88 h1 h2
  have hx4 : (1648967/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1662649/1048576) := imul_nn (1648967/1048576) (1662649/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1617/1024) (6841/1048576) (by norm_num) hx4
  have hc4 : (-148290013/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1113189/625000000) := cos_encl2 _ (1617/1024) (isub (-148290013/10000000000) (-1113189/625000000) (imul_py (-83051403/10000000000) (-41524817/5000000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-6523861/1000000000) (6523861/1000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (999890047/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000196953/10000000000) := sin_encl2 _ (1617/1024) (iadd (999890047/1000000000) (10000196953/10000000000) (imul_nn (1999888461/2000000000) (4999827559/5000000000) pt51.2 hd4.1 (by norm_num)) (imul_nx (-108367/2000000000) (108367/2000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-66534381/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-7820159/10000000000) := imul_px (-66534381/10000000000) (-7820159/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4390146171/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (179474503/400000000) := imul_nn (4390146171/10000000000) (179474503/400000000) hp4 hs4 (by norm_num)
  have hS4 : (16193242041/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16414136431/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14016265063/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7148891961/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp89 rp90 h1 h2
  have hx5 : (956941/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (965107/524288) := imul_nn (956941/524288) (965107/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1877/1024) (4083/524288) (by norm_num) hx5
  have hc5 : (-2667385929/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-314609631/1250000000) := cos_encl2 _ (1877/1024) (isub (-2667385929/10000000000) (-314609631/1250000000) (imul_py (-324021349/1250000000) (-518418437/2000000000) pt54.1 hd5.1 (by norm_num)) (imul_px (-75215137/10000000000) (75215137/10000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2409427729/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2419594479/2500000000) := sin_encl2 _ (1877/1024) (iadd (2409427729/2500000000) (2419594479/2500000000) (imul_nn (9657897977/10000000000) (1931638171/2000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-20187061/10000000000) (20187061/10000000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-8415579/80000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-193587973/2000000000) := imul_px (-8415579/80000000) (-193587973/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (3706468147/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3727441/9765625) := imul_nn (3706468147/10000000000) (3727441/9765625) hp5 hs5 (by norm_num)
  have hS5 : (7570647333/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7723098283/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1772273321/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9057341753/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp91 rp92 h1 h2
  have hx6 : (2131259/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2149061/1048576) := imul_nn (2131259/1048576) (2149061/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1045/512) (8901/1048576) (by norm_num) hx6
  have hc6 : (-287905729/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4454980973/10000000000) := cos_encl2 _ (1045/512) (isub (-287905729/625000000) (-4454980973/10000000000) (imul_py (-4530817939/10000000000) (-2265327349/5000000000) pt57.1 hd6.1 (by norm_num)) (imul_px (-3026949/400000000) (3026949/400000000) pt57.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (110948847/125000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (279785939/312500000) := sin_encl2 _ (1045/512) (iadd (110948847/125000000) (279785939/312500000) (imul_nn (8914368311/10000000000) (8914689497/10000000000) pt57.2 hd6.1 (by norm_num)) (imul_nx (-38460551/10000000000) (38460551/10000000000) pt57.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-102183733/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1537511587/10000000000) := imul_px (-102183733/625000000) (-1537511587/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (382908791/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1588829609/5000000000) := imul_nn (382908791/1250000000) (1588829609/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (6753177469/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13908684979/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10393001769/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5323085681/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp93 rp94 h1 h2
  have hx7 : (578547/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (583437/262144) := imul_nn (578547/262144) (583437/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4539/2048) (2445/262144) (by norm_num) hx7
  have hc7 : (-3045289951/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-742664083/1250000000) := cos_encl2 _ (4539/2048) (isub (-3045289951/5000000000) (-742664083/1250000000) (imul_py (-6016077121/10000000000) (-1203163089/2000000000) pt60.1 hd7.1 (by norm_num)) (imul_px (-74502781/10000000000) (74502781/10000000000) pt60.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3965728939/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8044028441/10000000000) := sin_encl2 _ (4539/2048) (iadd (3965728939/5000000000) (8044028441/10000000000) (imul_nn (3993784719/5000000000) (7987916881/10000000000) pt60.2 hd7.1 (by norm_num)) (imul_nx (-1402789/250000000) (1402789/250000000) pt60.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-988681849/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-935567809/5000000000) := imul_px (-988681849/5000000000) (-935567809/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1248952393/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1305784513/5000000000) := imul_nn (1248952393/5000000000) (1305784513/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (288224781/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12037549361/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5820977081/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (95615647/40000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp95 rp96 h1 h2
  have hx8 : (1236725/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1246987/524288) := imul_nn (1236725/524288) (1246987/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4851/2048) (5131/524288) (by norm_num) hx8
  have hc8 : (-7226941461/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-177248251/250000000) := cos_encl2 _ (4851/2048) (isub (-7226941461/10000000000) (-177248251/250000000) (imul_py (-178965179/250000000) (-7158264341/10000000000) pt63.1 hd8.1 (by norm_num)) (imul_px (-68334301/10000000000) (68334301/10000000000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3456019107/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (705248953/1000000000) := sin_encl2 _ (4851/2048) (iadd (3456019107/5000000000) (705248953/1000000000) (imul_nn (6982096681/10000000000) (6982431063/10000000000) pt63.2 hd8.1 (by norm_num)) (imul_nx (-70058467/10000000000) (70058467/10000000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-434396007/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1031340381/5000000000) := imul_px (-434396007/2000000000) (-1031340381/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2010926507/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2119550371/10000000000) := imul_nn (2010926507/10000000000) (2119550371/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1871402241/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9974868599/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (25294834831/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (26023462121/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp97 rp98 h1 h2
  have hx9 : (2613551/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2635473/1048576) := imul_nn (2613551/1048576) (2635473/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2563/1024) (10961/1048576) (by norm_num) hx9
  have hc9 : (-8091249133/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7966182431/10000000000) := cos_encl2 _ (2563/1024) (isub (-8091249133/10000000000) (-7966182431/10000000000) (imul_py (-8028935113/10000000000) (-8028496451/10000000000) pt66.1 hd9.1 (by norm_num)) (imul_px (-3115701/500000000) (3115701/500000000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1175394167/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3022576523/5000000000) := sin_encl2 _ (2563/1024) (iadd (1175394167/2000000000) (3022576523/5000000000) (imul_nn (2980449547/5000000000) (5961224787/10000000000) pt66.2 hd9.1 (by norm_num)) (imul_nx (-83928259/10000000000) (83928259/10000000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2271665269/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2161068269/10000000000) := imul_px (-2271665269/10000000000) (-2161068269/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (199288293/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (106075743/625000000) := imul_nn (199288293/1250000000) (106075743/625000000) hp9 hs9 (by norm_num)
  have hS9 : (442834121/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (781380033/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1075565647/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (27720674009/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-659289403/2000000000) (-1439210893/5000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (381279619/125000000) (15852760449/5000000000) hT hI9 (by norm_num)
  have e3 := icmul (-20444987421/10000000000) (-19449614421/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (1690233771/2500000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (9377484691/10000000000) := iadd (1690233771/2500000000) (9377484691/10000000000) (iadd (5441184501/2000000000) (3603387389/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (125584989/156250000) (558564633/625000000) hT hS9 (by norm_num)
  have f2 := imul_py (-2923664837/2500000000) (-5461856801/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (1793594637/1250000000) (954681687/625000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (1843122953/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (314146819/500000000) := isub (1843122953/5000000000) (314146819/500000000) (isub (9480576449/5000000000) (5157923369/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1690233771/2500000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1843122953/5000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (37/64) (19/32) (183/160) (4710301/16777216) (1690233771/2500000000) (1843122953/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (9/8) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  rcases le_total σ (37/64) with g1 | g1
  · 
    rcases le_total t (363/320) with g2 | g2
    · 
      exact bx0 σ t h1 g1 h3 g2
    · 
      rcases le_total σ (73/128) with g3 | g3
      · 
        exact bx1 σ t h1 g3 g2 h4
      · 
        exact bx2 σ t g3 g1 g2 h4
  · 
    rcases le_total t (363/320) with g4 | g4
    · 
      exact bx3 σ t g1 h2 h3 g4
    · 
      exact bx4 σ t g1 h2 g4 h4

theorem zeta_ne_zero_rect (s : ℂ) : (9/16) ≤ s.re → s.re ≤ (19/32) → (9/8) ≤ |s.im| → |s.im| ≤ (183/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c86
end EM

#print axioms EM.RB_T120_c86.zeta_ne_zero_rect
