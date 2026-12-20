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

namespace RB_T120_c88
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

theorem pt0 : ((141317423/200000000) ≤ Real.cos (805/1024) ∧ Real.cos (805/1024) ≤ (7065871151/10000000000)) ∧ ((442266291/625000000) ≤ Real.sin (805/1024) ∧ Real.sin (805/1024) ≤ (7076260657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 39 64 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 38 64 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((12461989/39062500) ≤ Real.cos (319/256) ∧ Real.cos (319/256) ≤ (638053837/2000000000)) ∧ ((9477456543/10000000000) ≤ Real.sin (319/256) ∧ Real.sin (319/256) ≤ (296170517/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 39 64 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 38 64 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-19575783/10000000000) ≤ Real.cos (3221/2048) ∧ Real.cos (3221/2048) ≤ (-9787891/5000000000)) ∧ ((9999980839/10000000000) ≤ Real.sin (3221/2048) ∧ Real.sin (3221/2048) ≤ (249999521/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 39 64 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 38 64 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-504272639/2000000000) ≤ Real.cos (3739/2048) ∧ Real.cos (3739/2048) ≤ (-1260681597/5000000000)) ∧ ((9676917259/10000000000) ≤ Real.sin (3739/2048) ∧ Real.sin (3739/2048) ≤ (483845863/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 39 64 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 38 64 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-17408843/39062500) ≤ Real.cos (4163/2048) ∧ Real.cos (4163/2048) ≤ (-4456663807/10000000000)) ∧ ((895199127/1000000000) ≤ Real.sin (4163/2048) ∧ Real.sin (4163/2048) ≤ (8951991271/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 39 64 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 38 64 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2972819681/5000000000) ≤ Real.cos (4521/2048) ∧ Real.cos (4521/2048) ≤ (-5945639361/10000000000)) ∧ ((1608096671/2000000000) ≤ Real.sin (4521/2048) ∧ Real.sin (4521/2048) ≤ (2010120839/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 39 64 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 38 64 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3545039547/5000000000) ≤ Real.cos (4831/2048) ∧ Real.cos (4831/2048) ≤ (-7090079093/10000000000)) ∧ ((3526002639/5000000000) ≤ Real.sin (4831/2048) ∧ Real.sin (4831/2048) ≤ (7052005279/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 39 64 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 38 64 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-248980883/312500000) ≤ Real.cos (5105/2048) ∧ Real.cos (5105/2048) ≤ (-1593477651/2000000000)) ∧ ((1208647581/2000000000) ≤ Real.sin (5105/2048) ∧ Real.sin (5105/2048) ≤ (3021618953/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 39 64 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 38 64 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-4314600817/5000000000) ≤ Real.cos (5349/2048) ∧ Real.cos (5349/2048) ≤ (-8629201633/10000000000)) ∧ ((5053402731/10000000000) ≤ Real.sin (5349/2048) ∧ Real.sin (5349/2048) ≤ (1263350683/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 39 64 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 38 64 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 40 64 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 39 64 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 40 64 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 39 64 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 40 64 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 39 64 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 40 64 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 39 64 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 40 64 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 39 64 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt37 : ((3485984633/5000000000) ≤ Real.cos (1637/2048) ∧ Real.cos (1637/2048) ≤ (6971969267/10000000000)) ∧ ((7168796589/10000000000) ≤ Real.sin (1637/2048) ∧ Real.sin (1637/2048) ≤ (716879659/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((2995250063/10000000000) ≤ Real.cos (1297/1024) ∧ Real.cos (1297/1024) ≤ (187203129/625000000)) ∧ ((19081769/20000000) ≤ Real.sin (1297/1024) ∧ Real.sin (1297/1024) ≤ (9540884501/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-27832891/1000000000) ≤ Real.cos (1637/1024) ∧ Real.cos (1637/1024) ≤ (-278328909/10000000000)) ∧ ((99961259/100000000) ≤ Real.sin (1637/1024) ∧ Real.sin (1637/1024) ≤ (9996125901/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-351639587/1250000000) ≤ Real.cos (3801/2048) ∧ Real.cos (3801/2048) ≤ (-562623339/2000000000)) ∧ ((959616457/1000000000) ≤ Real.sin (3801/2048) ∧ Real.sin (3801/2048) ≤ (9596164571/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((-4751386889/10000000000) ≤ Real.cos (4231/2048) ∧ Real.cos (4231/2048) ≤ (-593923361/1250000000)) ∧ ((1759821839/2000000000) ≤ Real.sin (4231/2048) ∧ Real.sin (4231/2048) ≤ (2199777299/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-3116110297/5000000000) ≤ Real.cos (4595/2048) ∧ Real.cos (4595/2048) ≤ (-6232220593/10000000000)) ∧ ((31281797/40000000) ≤ Real.sin (4595/2048) ∧ Real.sin (4595/2048) ≤ (7820449251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-7360069387/10000000000) ≤ Real.cos (4911/2048) ∧ Real.cos (4911/2048) ≤ (-3680034693/5000000000)) ∧ ((3384869961/5000000000) ≤ Real.sin (4911/2048) ∧ Real.sin (4911/2048) ≤ (6769739923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-8208485189/10000000000) ≤ Real.cos (5189/2048) ∧ Real.cos (5189/2048) ≤ (-2052121297/2500000000)) ∧ ((1427864903/2500000000) ≤ Real.sin (5189/2048) ∧ Real.sin (5189/2048) ≤ (5711459613/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-17681183/20000000) ≤ Real.cos (2719/1024) ∧ Real.cos (2719/1024) ≤ (-8840591499/10000000000)) ∧ ((1168437577/2500000000) ≤ Real.sin (2719/1024) ∧ Real.sin (2719/1024) ≤ (4673750309/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-929973367/1000000000) ≤ Real.cos (5663/2048) ∧ Real.cos (5663/2048) ≤ (-9299733669/10000000000)) ∧ ((919067247/2500000000) ≤ Real.sin (5663/2048) ∧ Real.sin (5663/2048) ≤ (3676268989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp47 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (39/64) 39 64 (3891535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 38 64 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt49 : ((-601284671/625000000) ≤ Real.cos (1467/512) ∧ Real.cos (1467/512) ≤ (-1924110947/2000000000)) ∧ ((682134819/2500000000) ≤ Real.sin (1467/512) ∧ Real.sin (1467/512) ≤ (2728539277/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp50 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (39/64) 39 64 (3690571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 38 64 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt52 : ((-2457765811/2500000000) ≤ Real.cos (6057/2048) ∧ Real.cos (6057/2048) ≤ (-9831063243/10000000000)) ∧ ((1830353929/10000000000) ≤ Real.sin (6057/2048) ∧ Real.sin (6057/2048) ≤ (183035393/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp53 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (39/64) 39 64 (3514879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 38 64 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt55 : ((-2487851509/2500000000) ≤ Real.cos (779/256) ∧ Real.cos (779/256) ≤ (-1990281207/2000000000)) ∧ ((61540063/625000000) ≤ Real.sin (779/256) ∧ Real.sin (779/256) ≤ (984641009/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp56 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (39/64) 39 64 (3359679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 38 64 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt58 : ((-4999094289/5000000000) ≤ Real.cos (6395/2048) ∧ Real.cos (6395/2048) ≤ (-9998188577/10000000000)) ∧ ((38065821/2000000000) ≤ Real.sin (6395/2048) ∧ Real.sin (6395/2048) ≤ (95164553/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp59 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (39/64) 39 64 (1610679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((15:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1680297/8388608) :=
  rpow_hi 15 (by norm_num) (19/32) 38 64 (1680297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 40 64 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 39 64 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (9/8) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/8) ≤ t ∧ t ≤ (183/160) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (408671/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (415649/524288) := imul_nn (408671/524288) (415649/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (805/1024) (3489/524288) (by norm_num) hx2
  have hc2 : (350931201/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3556480911/5000000000) := cos_encl2 _ (805/1024) (isub (350931201/500000000) (3556480911/5000000000) (imul_nn (7065714691/10000000000) (7065871151/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-47090671/10000000000) (47090671/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1405816487/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7123282189/10000000000) := sin_encl2 _ (805/1024) (iadd (1405816487/2000000000) (7123282189/10000000000) (imul_nn (7076103967/10000000000) (7076260657/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11755383/2500000000) (11755383/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4600570791/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4713179797/10000000000) := imul_nn (4600570791/10000000000) (4713179797/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2303713039/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2360009131/5000000000) := imul_nn (2303713039/5000000000) (2360009131/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14600570791/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14713179797/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2303713039/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2360009131/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (161959/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (164697/131072) := imul_nn (161959/131072) (164697/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (319/256) (1369/131072) (by norm_num) hx3
  have hc3 : (386388317/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1644628909/5000000000) := cos_encl2 _ (319/256) (isub (386388317/1250000000) (1644628909/5000000000) (imul_nn (3190095169/10000000000) (638053837/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-98988633/10000000000) (98988633/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (75548947/80000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9510777761/10000000000) := sin_encl2 _ (319/256) (iadd (75548947/80000000) (9510777761/10000000000) (imul_nn (1184617449/1250000000) (296170517/312500000) pt3.2 hd3.1 (by norm_num)) (imul_px (-33321217/10000000000) (33321217/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (49455899/312500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (428299251/2500000000) := imul_nn (49455899/312500000) (428299251/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1208739023/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4953651209/10000000000) := imul_nn (1208739023/2500000000) (4953651209/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16183159559/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16426376801/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (944238217/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9673669471/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1635339/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1662965/1048576) := imul_nn (1635339/1048576) (1662965/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3221/2048) (13813/1048576) (by norm_num) hx4
  have hc4 : (-37826641/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (56078349/5000000000) := cos_encl2 _ (3221/2048) (isub (-37826641/2500000000) (56078349/5000000000) (imul_py (-19575783/10000000000) (-19574083/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-131730781/10000000000) (131730781/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998855313/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5000119357/5000000000) := sin_encl2 _ (3221/2048) (iadd (9998855313/10000000000) (5000119357/5000000000) (imul_nn (9999113187/10000000000) (249999521/250000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-128937/5000000000) (128937/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-66433143/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (24621939/5000000000) := imul_px (-66433143/10000000000) (24621939/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2148027379/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (175629469/400000000) := imul_nn (2148027379/5000000000) (175629469/400000000) hp4 hs4 (by norm_num)
  have hS4 : (1007295401/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16475620679/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (214663077/156250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3516101549/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (949261/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (965107/524288) := imul_nn (949261/524288) (965107/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3739/2048) (7923/524288) (by norm_num) hx5
  have hc5 : (-1333800013/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-118741923/500000000) := cos_encl2 _ (3739/2048) (isub (-1333800013/5000000000) (-118741923/500000000) (imul_py (-504272639/2000000000) (-2521075291/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-146236831/10000000000) (146236831/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9637709651/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2428754977/2500000000) := sin_encl2 _ (3739/2048) (iadd (9637709651/10000000000) (2428754977/2500000000) (imul_nn (9675812299/10000000000) (483845863/500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-4762831/1250000000) (4762831/1250000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-512952831/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-890633499/10000000000) := imul_px (-512952831/5000000000) (-890633499/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3614421451/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3736202513/10000000000) := imul_nn (3614421451/10000000000) (3736202513/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7545410377/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (779249359/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17352858379/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17800608709/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2113645/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2149267/1048576) := imul_nn (2113645/1048576) (2149267/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4163/2048) (17811/1048576) (by norm_num) hx6
  have hc6 : (-4608721377/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2151981659/5000000000) := cos_encl2 _ (4163/2048) (isub (-4608721377/10000000000) (-2151981659/5000000000) (imul_py (-17408843/39062500) (-4456020887/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-152057569/10000000000) (152057569/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8874999437/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9027691687/10000000000) := sin_encl2 _ (4163/2048) (iadd (8874999437/10000000000) (9027691687/10000000000) (imul_nn (8950699853/10000000000) (8951991271/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1182819/156250000) (1182819/156250000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-318114429/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2821061/19531250) := imul_px (-318114429/2000000000) (-2821061/19531250) hp6 hc6 (by norm_num)
  have hi6 : (2978394431/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (155782849/500000000) := imul_nn (2978394431/10000000000) (155782849/500000000) hp6 hs6 (by norm_num)
  have hS6 : (13500248609/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3535150987/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2033125281/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (20916265689/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2295489/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2334015/1048576) := imul_nn (2295489/1048576) (2334015/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4521/2048) (19263/1048576) (by norm_num) hx7
  have hc7 : (-3046674047/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5796927361/10000000000) := cos_encl2 _ (4521/2048) (isub (-3046674047/5000000000) (-5796927361/10000000000) (imul_py (-2972819681/5000000000) (-5944636093/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36927183/2500000000) (36927183/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7929901471/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1018713561/1250000000) := sin_encl2 _ (4521/2048) (iadd (7929901471/10000000000) (1018713561/1250000000) (imul_nn (8039126603/10000000000) (2010120839/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-27306283/2500000000) (27306283/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-959509463/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-885494909/5000000000) := imul_px (-959509463/5000000000) (-885494909/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2422623899/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2566642277/10000000000) := imul_nn (2422623899/10000000000) (2566642277/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11581229683/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1236961413/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (22753876709/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (11741453983/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2453009/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2493935/1048576) := imul_nn (2453009/1048576) (2493935/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4831/2048) (20463/1048576) (by norm_num) hx8
  have hc8 : (-3613849621/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6951108863/10000000000) := cos_encl2 _ (4831/2048) (isub (-3613849621/5000000000) (-6951108863/10000000000) (imul_py (-3545039547/5000000000) (-7088729011/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-34405037/2500000000) (34405037/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3456149643/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7190368439/10000000000) := sin_encl2 _ (4831/2048) (iadd (3456149643/5000000000) (7190368439/10000000000) (imul_nn (3525331223/5000000000) (7052005279/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-3459079/250000000) (3459079/250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-420552851/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-978821359/5000000000) := imul_px (-420552851/2000000000) (-978821359/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1946712767/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (418380711/2000000000) := imul_nn (1946712767/10000000000) (418380711/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (2369616357/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2602992853/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6175147369/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (25574811521/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2591951/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2635569/1048576) := imul_nn (2591951/1048576) (2635569/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5105/2048) (21809/1048576) (by norm_num) hx9
  have hc9 : (-8093079647/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-979996697/1250000000) := cos_encl2 _ (5105/2048) (isub (-8093079647/10000000000) (-979996697/1250000000) (imul_py (-248980883/312500000) (-7965664967/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-125691391/10000000000) (125691391/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1469054903/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6208949091/10000000000) := sin_encl2 _ (5105/2048) (iadd (1469054903/2500000000) (6208949091/10000000000) (imul_nn (6041930797/10000000000) (3021618953/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-33142237/2000000000) (33142237/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-548873849/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1027526129/5000000000) := imul_px (-548873849/2500000000) (-1027526129/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (770151727/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1684367353/10000000000) := imul_nn (770151727/5000000000) (1684367353/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (455185627/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4178459577/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2624089293/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (13629589437/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2715865/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2761511/1048576) := imul_nn (2715865/1048576) (2761511/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5349/2048) (22823/1048576) (by norm_num) hx10
  have hc10 : (-8739192527/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4258583357/5000000000) := cos_encl2 _ (5349/2048) (isub (-8739192527/10000000000) (-4258583357/5000000000) (imul_py (-4314600817/5000000000) (-8627157607/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-109990893/10000000000) (109990893/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4750376/9765625) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (20473529/39062500) := sin_encl2 _ (5349/2048) (iadd (4750376/9765625) (20473529/39062500) (imul_nn (1263051429/2500000000) (1263350683/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-46955173/2500000000) (46955173/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1113503447/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-130857897/625000000) := imul_px (-1113503447/5000000000) (-130857897/625000000) hp10 hc10 (by norm_num)
  have hi10 : (1195783933/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1335620043/10000000000) := imul_nn (1195783933/10000000000) (1335620043/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2527981569/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3131596401/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (27436676863/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (28594798917/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-636105519/2500000000) (-617183/3125000) hM hS10 (by norm_num)
  have e2 := imul_nn (3086626147/1000000000) (16352650631/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (-1113503447/500000000) (-130857897/62500000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (3025885227/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (4896526071/5000000000) := iadd (3025885227/5000000000) (4896526071/5000000000) (iadd (14160919697/5000000000) (15365157831/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (568795853/1000000000) (447720423/625000000) hT hS10 (by norm_num)
  have f2 := imul_py (-11616637061/10000000000) (-10717451899/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (1195783933/1000000000) (1335620043/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (3049209999/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (6822324499/10000000000) := isub (3049209999/10000000000) (6822324499/10000000000) (isub (16405410429/10000000000) (18780163829/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3025885227/5000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3049209999/10000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (19/32) (39/64) (183/160) (4275335/16777216) (3025885227/5000000000) (3049209999/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (9/8) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/8) ≤ t ∧ t ≤ (183/160) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp27 rp28 h1 h2
  have hx2 : (408671/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (415649/524288) := imul_nn (408671/524288) (415649/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (805/1024) (3489/524288) (by norm_num) hx2
  have hc2 : (350931201/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3556480911/5000000000) := cos_encl2 _ (805/1024) (isub (350931201/500000000) (3556480911/5000000000) (imul_nn (7065714691/10000000000) (7065871151/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-47090671/10000000000) (47090671/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1405816487/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7123282189/10000000000) := sin_encl2 _ (805/1024) (iadd (1405816487/2000000000) (7123282189/10000000000) (imul_nn (7076103967/10000000000) (7076260657/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11755383/2500000000) (11755383/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (455101351/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4662409497/10000000000) := imul_nn (455101351/1000000000) (4662409497/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4557794951/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2334587149/5000000000) := imul_nn (4557794951/10000000000) (2334587149/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1455101351/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14662409497/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4557794951/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2334587149/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp29 rp30 h1 h2
  have hx3 : (161959/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (164697/131072) := imul_nn (161959/131072) (164697/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (319/256) (1369/131072) (by norm_num) hx3
  have hc3 : (386388317/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1644628909/5000000000) := cos_encl2 _ (319/256) (isub (386388317/1250000000) (1644628909/5000000000) (imul_nn (3190095169/10000000000) (638053837/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-98988633/10000000000) (98988633/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (75548947/80000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9510777761/10000000000) := sin_encl2 _ (319/256) (iadd (75548947/80000000) (9510777761/10000000000) (imul_nn (1184617449/1250000000) (296170517/312500000) pt3.2 hd3.1 (by norm_num)) (imul_px (-33321217/10000000000) (33321217/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1555654093/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (842019751/5000000000) := imul_nn (1555654093/10000000000) (842019751/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (95053363/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4869343277/10000000000) := imul_nn (95053363/200000000) (4869343277/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16106667603/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16346448999/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9310463101/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (381540703/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4 : (1635339/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1662965/1048576) := imul_nn (1635339/1048576) (1662965/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3221/2048) (13813/1048576) (by norm_num) hx4
  have hc4 : (-37826641/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (56078349/5000000000) := cos_encl2 _ (3221/2048) (isub (-37826641/2500000000) (56078349/5000000000) (imul_py (-19575783/10000000000) (-19574083/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-131730781/10000000000) (131730781/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998855313/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5000119357/5000000000) := sin_encl2 _ (3221/2048) (iadd (9998855313/10000000000) (5000119357/5000000000) (imul_nn (9999113187/10000000000) (249999521/250000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-128937/5000000000) (128937/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-4063101/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (24094341/5000000000) := imul_px (-4063101/625000000) (24094341/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2101999683/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1074163031/2500000000) := imul_nn (2101999683/5000000000) (1074163031/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (16041657987/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16394637681/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13514462467/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13835169699/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp33 rp34 h1 h2
  have hx5 : (949261/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (965107/524288) := imul_nn (949261/524288) (965107/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3739/2048) (7923/524288) (by norm_num) hx5
  have hc5 : (-1333800013/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-118741923/500000000) := cos_encl2 _ (3739/2048) (isub (-1333800013/5000000000) (-118741923/500000000) (imul_py (-504272639/2000000000) (-2521075291/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-146236831/10000000000) (146236831/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9637709651/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2428754977/2500000000) := sin_encl2 _ (3739/2048) (iadd (9637709651/10000000000) (2428754977/2500000000) (imul_nn (9675812299/10000000000) (483845863/500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-4762831/1250000000) (4762831/1250000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-500214199/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-217128917/2500000000) := imul_px (-500214199/5000000000) (-217128917/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (1762330781/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3643417943/10000000000) := imul_nn (1762330781/5000000000) (3643417943/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (15041229589/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15526122013/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17039124029/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8739293821/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp35 rp36 h1 h2
  have hx6 : (2113645/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2149267/1048576) := imul_nn (2113645/1048576) (2149267/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4163/2048) (17811/1048576) (by norm_num) hx6
  have hc6 : (-4608721377/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2151981659/5000000000) := cos_encl2 _ (4163/2048) (isub (-4608721377/10000000000) (-2151981659/5000000000) (imul_py (-17408843/39062500) (-4456020887/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-152057569/10000000000) (152057569/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8874999437/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9027691687/10000000000) := sin_encl2 _ (4163/2048) (iadd (8874999437/10000000000) (9027691687/10000000000) (imul_nn (8950699853/10000000000) (8951991271/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1182819/156250000) (1182819/156250000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-154665951/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-351126683/2500000000) := imul_px (-154665951/1000000000) (-351126683/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (1448083491/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (378704961/1250000000) := imul_nn (1448083491/5000000000) (378704961/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (13494570079/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14121615281/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (19935291011/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2050822733/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-551625597/1000000000) (-5060463779/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (22427202387/10000000000) (23456285009/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-463997853/500000000) (-1053380049/1250000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7630989357/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (4984390419/5000000000) := iadd (7630989357/10000000000) (4984390419/5000000000) (iadd (16910946417/10000000000) (1839582123/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7590695669/5000000000) (8075798739/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-8011026301/10000000000) (-7475734129/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (4344250473/2500000000) (1136114883/625000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4479287339/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6785621887/10000000000) := isub (4479287339/10000000000) (6785621887/10000000000) (isub (22657125467/10000000000) (24162623779/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7630989357/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4479287339/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (39/64) (5/8) (183/160) (2815167/8388608) (7630989357/10000000000) (4479287339/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (183/160) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (183/160) ≤ t ∧ t ≤ (93/80) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (831297/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (844991/1048576) := imul_nn (831297/1048576) (844991/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1637/2048) (6847/1048576) (by norm_num) hx2
  have hc2 : (6925009763/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7018780133/10000000000) := cos_encl2 _ (1637/2048) (isub (6925009763/10000000000) (7018780133/10000000000) (imul_nn (6971820629/10000000000) (6971969267/10000000000) pt37.1 hd2.1 (by norm_num)) (imul_px (-23405433/5000000000) (23405433/5000000000) pt37.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3561559067/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1803580553/2500000000) := sin_encl2 _ (1637/2048) (iadd (3561559067/5000000000) (1803580553/2500000000) (imul_nn (1792160939/2500000000) (716879659/1000000000) pt37.2 hd2.1 (by norm_num)) (imul_px (-22762811/5000000000) (22762811/5000000000) pt37.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4539208477/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4650773271/10000000000) := imul_nn (4539208477/10000000000) (4650773271/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (14590827/31250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2390171531/5000000000) := imul_nn (14590827/31250000) (2390171531/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14539208477/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14650773271/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (14590827/31250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2390171531/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1317081/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1339175/1048576) := imul_nn (1317081/1048576) (1339175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1297/1024) (11047/1048576) (by norm_num) hx3
  have hc3 : (2894568329/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1547882787/5000000000) := cos_encl2 _ (1297/1024) (isub (2894568329/10000000000) (1547882787/5000000000) (imul_nn (2995083839/10000000000) (187203129/625000000) pt38.1 hd3.1 (by norm_num)) (imul_px (-10051551/1000000000) (10051551/1000000000) pt38.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9508799343/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (478622009/500000000) := sin_encl2 _ (1297/1024) (iadd (9508799343/10000000000) (478622009/500000000) (imul_nn (4770177511/5000000000) (9540884501/10000000000) pt38.2 hd3.1 (by norm_num)) (imul_px (-31555679/10000000000) (31555679/10000000000) pt38.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (18524561/125000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (161241733/1000000000) := imul_nn (18524561/125000000) (161241733/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (4868327529/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2492883919/5000000000) := imul_nn (4868327529/10000000000) (2492883919/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (16021173357/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16263190601/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9537392169/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (97661109/100000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1662595/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1689981/1048576) := imul_nn (1662595/1048576) (1689981/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1637/1024) (13693/1048576) (by norm_num) hx4
  have hc4 : (-25554059/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-147769143/10000000000) := cos_encl2 _ (1637/1024) (isub (-25554059/625000000) (-147769143/10000000000) (imul_py (-27832891/1000000000) (-278305177/10000000000) pt39.1 hd4.1 (by norm_num)) (imul_px (-65268017/5000000000) (65268017/5000000000) pt39.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9991638983/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1999952101/2000000000) := sin_encl2 _ (1637/1024) (iadd (9991638983/10000000000) (1999952101/2000000000) (imul_nn (9995273587/10000000000) (9996125901/10000000000) pt39.2 hd4.1 (by norm_num)) (imul_nx (-908651/2500000000) (908651/2500000000) pt39.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-44879387/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-634897/100000000) := imul_px (-44879387/2500000000) (-634897/100000000) hp4 hc4 (by norm_num)
  have hi4 : (1073238557/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4390526761/10000000000) := imul_nn (1073238557/2500000000) (4390526761/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15841655809/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16199700901/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13830346397/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14156637661/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1930213/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1962011/1048576) := imul_nn (1930213/1048576) (1962011/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3801/2048) (15899/1048576) (by norm_num) hx5
  have hc5 : (-1479309117/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-666822947/2500000000) := cos_encl2 _ (3801/2048) (isub (-1479309117/5000000000) (-666822947/2500000000) (imul_py (-351639587/1250000000) (-1406396663/5000000000) pt40.1 hd5.1 (by norm_num)) (imul_px (-72750769/5000000000) (72750769/5000000000) pt40.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (597025481/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9638818363/10000000000) := sin_encl2 _ (3801/2048) (iadd (597025481/625000000) (9638818363/10000000000) (imul_nn (599691343/625000000) (9596164571/10000000000) pt40.2 hd5.1 (by norm_num)) (imul_nx (-1332931/312500000) (1332931/312500000) pt40.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1137825449/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-250078001/2500000000) := imul_px (-1137825449/10000000000) (-250078001/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (3582430737/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1853448461/5000000000) := imul_nn (3582430737/10000000000) (1853448461/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (367595759/250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15199388897/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8706388567/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17863534583/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2148443/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2184101/1048576) := imul_nn (2148443/1048576) (2184101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4231/2048) (17829/1048576) (by norm_num) hx6
  have hc6 : (-2450499333/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-143784009/312500000) := cos_encl2 _ (4231/2048) (isub (-2450499333/5000000000) (-143784009/312500000) (imul_py (-4751386889/10000000000) (-950140013/2000000000) pt41.1 hd6.1 (by norm_num)) (imul_px (-149611777/10000000000) (149611777/10000000000) pt41.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (136203893/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (887989731/1000000000) := sin_encl2 _ (4231/2048) (iadd (136203893/156250000) (887989731/1000000000) (imul_nn (4398918633/5000000000) (2199777299/2500000000) pt41.2 hd6.1 (by norm_num)) (imul_nx (-40394057/5000000000) (40394057/5000000000) pt41.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1691443531/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-772048259/5000000000) := imul_px (-1691443531/10000000000) (-772048259/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (2925387301/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3064649857/10000000000) := imul_nn (2925387301/10000000000) (3064649857/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13012386829/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13655292379/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4067632887/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (523204611/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1166637/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1186003/524288) := imul_nn (1166637/524288) (1186003/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4595/2048) (9683/524288) (by norm_num) hx7
  have hc7 : (-797081919/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6086722933/10000000000) := cos_encl2 _ (4595/2048) (isub (-797081919/1250000000) (-6086722933/10000000000) (imul_py (-3116110297/5000000000) (-6231157691/10000000000) pt42.1 hd7.1 (by norm_num)) (imul_px (-72217379/5000000000) (72217379/5000000000) pt42.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7704013487/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7935551241/10000000000) := sin_encl2 _ (4595/2048) (iadd (7704013487/10000000000) (7935551241/10000000000) (imul_nn (7819115477/10000000000) (7820449251/10000000000) pt42.2 hd7.1 (by norm_num)) (imul_nx (-11510199/1000000000) (11510199/1000000000) pt42.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1004121389/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1859523791/10000000000) := imul_px (-1004121389/5000000000) (-1859523791/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2353614009/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2499196301/10000000000) := imul_nn (2353614009/10000000000) (2499196301/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11004144051/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2948942147/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5672944611/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (23427380741/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (623473/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (633743/262144) := imul_nn (623473/262144) (633743/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4911/2048) (5135/262144) (by norm_num) hx8
  have hc8 : (-3746339119/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-289041939/400000000) := cos_encl2 _ (4911/2048) (isub (-3746339119/5000000000) (-289041939/400000000) (imul_py (-7360069387/10000000000) (-3679328663/5000000000) pt43.1 hd8.1 (by norm_num)) (imul_px (-132608851/10000000000) (132608851/10000000000) pt43.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6624268617/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (276556497/400000000) := sin_encl2 _ (4911/2048) (iadd (6624268617/10000000000) (276556497/400000000) (imul_nn (6768441119/10000000000) (6769739923/10000000000) pt43.2 hd8.1 (by norm_num)) (imul_nx (-72086251/5000000000) (72086251/5000000000) pt43.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2179854951/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1017537019/5000000000) := imul_px (-2179854951/10000000000) (-1017537019/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1865594609/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (402294767/2000000000) := imul_nn (1865594609/10000000000) (402294767/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (88242891/100000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (195213891/200000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (24557373053/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1589928411/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1317575/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1339193/524288) := imul_nn (1317575/524288) (1339193/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5189/2048) (10809/524288) (by norm_num) hx9
  have hc9 : (-2081558919/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2022247557/2500000000) := cos_encl2 _ (5189/2048) (isub (-2081558919/2500000000) (-2022247557/2500000000) (imul_py (-8208485189/10000000000) (-1641348143/2000000000) pt44.1 hd9.1 (by norm_num)) (imul_px (-117750487/10000000000) (117750487/10000000000) pt44.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1108203063/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2940345053/5000000000) := sin_encl2 _ (5189/2048) (iadd (1108203063/2000000000) (2940345053/5000000000) (imul_nn (356890363/625000000) (5711459613/10000000000) pt44.2 hd9.1 (by norm_num)) (imul_nx (-169230493/10000000000) (169230493/10000000000) pt44.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-22587461/100000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1060162861/5000000000) := imul_px (-22587461/100000000) (-1060162861/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1452438063/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1595317063/10000000000) := imul_nn (1452438063/10000000000) (1595317063/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6565543/10000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1910092207/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6502452779/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (27034171639/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1380755/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1403501/524288) := imul_nn (1380755/524288) (1403501/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2719/1024) (11373/524288) (by norm_num) hx10
  have hc10 : (-4470987891/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-349485089/400000000) := cos_encl2 _ (2719/1024) (isub (-4470987891/5000000000) (-349485089/400000000) (imul_py (-17681183/20000000) (-8838511507/10000000000) pt45.1 hd10.1 (by norm_num)) (imul_px (-50692141/5000000000) (50692141/5000000000) pt45.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4480878129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (243276143/500000000) := sin_encl2 _ (2719/1024) (iadd (4480878129/10000000000) (243276143/500000000) (imul_nn (116816267/250000000) (4673750309/10000000000) pt45.2 hd10.1 (by norm_num)) (imul_nx (-191772551/10000000000) (191772551/10000000000) pt45.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-455736423/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1073898993/5000000000) := imul_px (-455736423/2000000000) (-1073898993/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (275377157/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (619940167/5000000000) := imul_nn (275377157/2500000000) (619940167/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (857372177/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2746285421/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (423614371/156250000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (28274051973/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp47 rp48 h1 h2
  have hx11 : (359477/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (365387/131072) := imul_nn (359477/131072) (365387/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5663/2048) (2955/131072) (by norm_num) hx11
  have hc11 : (-9382614643/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1151811163/1250000000) := cos_encl2 _ (5663/2048) (isub (-9382614643/10000000000) (-1151811163/1250000000) (imul_py (-929973367/1000000000) (-9297370277/10000000000) pt46.1 hd11.1 (by norm_num)) (imul_px (-82880973/10000000000) (82880973/10000000000) pt46.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (866418379/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3885930191/10000000000) := sin_encl2 _ (5663/2048) (iadd (866418379/2500000000) (3885930191/10000000000) (imul_nn (1837667359/5000000000) (3676268989/10000000000) pt46.2 hd11.1 (by norm_num)) (imul_nx (-104830601/5000000000) (104830601/5000000000) pt46.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-18075373/80000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2137333609/10000000000) := imul_px (-18075373/80000000) (-2137333609/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (401937657/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (233942111/2500000000) := imul_nn (401937657/5000000000) (233942111/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (101371963/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3355237233/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (13957597529/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (29209820417/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp50 rp51 h1 h2
  have hx12 : (1489903/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1514513/524288) := imul_nn (1489903/524288) (1514513/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1467/512) (12305/524288) (by norm_num) hx12
  have hc12 : (-2421148337/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4776933221/5000000000) := cos_encl2 _ (1467/512) (isub (-2421148337/2500000000) (-4776933221/5000000000) (imul_py (-601284671/625000000) (-4808952527/5000000000) pt49.1 hd12.1 (by norm_num)) (imul_px (-16009653/2500000000) (16009653/2500000000) pt49.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2501994087/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (118173319/400000000) := sin_encl2 _ (1467/512) (iadd (2501994087/10000000000) (118173319/400000000) (imul_nn (545557557/2000000000) (2728539277/10000000000) pt49.2 hd12.1 (by norm_num)) (imul_nx (-112896849/5000000000) (112896849/5000000000) pt49.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-138419693/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2101613427/10000000000) := imul_px (-138419693/625000000) (-2101613427/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (550376583/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (675609763/10000000000) := imul_nn (550376583/10000000000) (675609763/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-46818957/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (626811903/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (28465571641/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1494271509/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp53 rp54 h1 h2
  have hx13 : (768943/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (781649/262144) := imul_nn (768943/262144) (781649/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6057/2048) (6353/262144) (by norm_num) hx13
  have hc13 : (-4937710727/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4891909011/5000000000) := cos_encl2 _ (6057/2048) (isub (-4937710727/5000000000) (-4891909011/5000000000) (imul_py (-2457765811/2500000000) (-1228522029/1250000000) pt52.1 hd13.1 (by norm_num)) (imul_px (-4435821/1000000000) (4435821/1000000000) pt52.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1591562849/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (129287969/625000000) := sin_encl2 _ (6057/2048) (iadd (1591562849/10000000000) (129287969/625000000) (imul_nn (1829816423/10000000000) (183035393/1000000000) pt52.2 hd13.1 (by norm_num)) (imul_nx (-119126787/5000000000) (119126787/5000000000) pt52.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-215353581/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-256217543/1250000000) := imul_px (-215353581/1000000000) (-256217543/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (333437373/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (90220359/2000000000) := imul_nn (333437373/10000000000) (90220359/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1170405819/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-398058269/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (14399504507/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1213461279/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp56 rp57 h1 h2
  have hx14 : (3164637/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3216931/1048576) := imul_nn (3164637/1048576) (3216931/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (779/256) (26147/1048576) (by norm_num) hx14
  have hc14 : (-9975958771/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-310117483/312500000) := cos_encl2 _ (779/256) (isub (-9975958771/10000000000) (-310117483/312500000) (imul_py (-2487851509/2500000000) (-9948312191/10000000000) pt55.1 hd14.1 (by norm_num)) (imul_px (-4910547/2000000000) (4910547/2000000000) pt55.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (736189389/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1232786507/10000000000) := sin_encl2 _ (779/256) (iadd (736189389/10000000000) (1232786507/10000000000) (imul_nn (984334887/10000000000) (984641009/10000000000) pt55.2 hd14.1 (by norm_num)) (imul_nx (-124072749/5000000000) (124072749/5000000000) pt55.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-13011321/62500000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-62101793/312500000) := imul_px (-13011321/62500000) (-62101793/312500000) hp14 hc14 (by norm_num)
  have hi14 : (73711873/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (32157673/1250000000) := imul_nn (73711873/5000000000) (32157673/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-2211311499/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1391686957/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (723660819/250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (30593793359/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp59 rp60 h1 h2
  have hx15 : (3247449/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3301031/1048576) := imul_nn (3247449/1048576) (3301031/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6395/2048) (26791/1048576) (by norm_num) hx15
  have hc15 : (-5001525733/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1248757787/1250000000) := cos_encl2 _ (6395/2048) (isub (-5001525733/5000000000) (-1248757787/1250000000) (imul_py (-4999094289/5000000000) (-78085353/78125000) pt58.1 hd15.1 (by norm_num)) (imul_px (-607861/1250000000) (607861/1250000000) pt58.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-8148203/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (445781711/10000000000) := sin_encl2 _ (6395/2048) (iadd (-8148203/1250000000) (445781711/10000000000) (imul_nn (190266981/10000000000) (95164553/5000000000) pt58.2 hd15.1 (by norm_num)) (imul_nx (-51090521/2000000000) (51090521/2000000000) pt58.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2003681347/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-15345367/80000000) := imul_px (-2003681347/10000000000) (-15345367/80000000) hp15 hc15 (by norm_num)
  have hi15 : (-6528569/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (89293203/10000000000) := imul_px (-6528569/5000000000) (89293203/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1285260869/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4701544789/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (14466687811/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (15341543281/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (1836540933/10000000000) (2610686141/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (33092548367/10000000000) (35669088129/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-6011044041/2000000000) (-46036101/16000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (974773819/2000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (1901442229/2000000000) := iadd (974773819/2000000000) (1901442229/2000000000) (iadd (349290893/100000000) (3827977427/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3735289401/5000000000) (-1344347963/2500000000) hT hS15 (by norm_num)
  have f2 := imul_py (-3116250979/2500000000) (-2825524963/2500000000) hM hI15 (by norm_num)
  have f3 := icmul (-19585707/1000000000) (267879609/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (498424601/2000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (3641734567/5000000000) := isub (498424601/2000000000) (3641734567/5000000000) (isub (76630421/200000000) (221487877/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (974773819/2000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (498424601/2000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (19/32) (39/64) (93/80) (1680297/8388608) (974773819/2000000000) (498424601/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (183/160) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (183/160) ≤ t ∧ t ≤ (93/80) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp27 rp28 h1 h2
  have hx2 : (831297/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (844991/1048576) := imul_nn (831297/1048576) (844991/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1637/2048) (6847/1048576) (by norm_num) hx2
  have hc2 : (6925009763/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7018780133/10000000000) := cos_encl2 _ (1637/2048) (isub (6925009763/10000000000) (7018780133/10000000000) (imul_nn (6971820629/10000000000) (6971969267/10000000000) pt37.1 hd2.1 (by norm_num)) (imul_px (-23405433/5000000000) (23405433/5000000000) pt37.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3561559067/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1803580553/2500000000) := sin_encl2 _ (1637/2048) (iadd (3561559067/5000000000) (1803580553/2500000000) (imul_nn (1792160939/2500000000) (716879659/1000000000) pt37.2 hd2.1 (by norm_num)) (imul_px (-22762811/5000000000) (22762811/5000000000) pt37.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4490312189/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4600675213/10000000000) := imul_nn (4490312189/10000000000) (4600675213/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4618769543/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (7388827/15625000) := imul_nn (4618769543/10000000000) (7388827/15625000) hp2 hs2 (by norm_num)
  have hS2 : (14490312189/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14600675213/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4618769543/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (7388827/15625000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp29 rp30 h1 h2
  have hx3 : (1317081/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1339175/1048576) := imul_nn (1317081/1048576) (1339175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1297/1024) (11047/1048576) (by norm_num) hx3
  have hc3 : (2894568329/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1547882787/5000000000) := cos_encl2 _ (1297/1024) (isub (2894568329/10000000000) (1547882787/5000000000) (imul_nn (2995083839/10000000000) (187203129/625000000) pt38.1 hd3.1 (by norm_num)) (imul_px (-10051551/1000000000) (10051551/1000000000) pt38.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9508799343/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (478622009/500000000) := sin_encl2 _ (1297/1024) (iadd (9508799343/10000000000) (478622009/500000000) (imul_nn (4770177511/5000000000) (9540884501/10000000000) pt38.2 hd3.1 (by norm_num)) (imul_px (-31555679/10000000000) (31555679/10000000000) pt38.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1456742761/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (198121879/1250000000) := imul_nn (1456742761/10000000000) (198121879/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2392735813/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2450456651/5000000000) := imul_nn (2392735813/5000000000) (2450456651/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (318941099/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3237130049/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9404241169/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4814881291/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4 : (1662595/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1689981/1048576) := imul_nn (1662595/1048576) (1689981/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1637/1024) (13693/1048576) (by norm_num) hx4
  have hc4 : (-25554059/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-147769143/10000000000) := cos_encl2 _ (1637/1024) (isub (-25554059/625000000) (-147769143/10000000000) (imul_py (-27832891/1000000000) (-278305177/10000000000) pt39.1 hd4.1 (by norm_num)) (imul_px (-65268017/5000000000) (65268017/5000000000) pt39.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9991638983/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1999952101/2000000000) := sin_encl2 _ (1637/1024) (iadd (9991638983/10000000000) (1999952101/2000000000) (imul_nn (9995273587/10000000000) (9996125901/10000000000) pt39.2 hd4.1 (by norm_num)) (imul_nx (-908651/2500000000) (908651/2500000000) pt39.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-3513417/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-248517/40000000) := imul_px (-3513417/200000000) (-248517/40000000) hp4 hc4 (by norm_num)
  have hi4 : (2100482637/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4296446659/10000000000) := imul_nn (2100482637/5000000000) (4296446659/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (157713841/100000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3224704199/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13605206443/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13926209241/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp33 rp34 h1 h2
  have hx5 : (1930213/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1962011/1048576) := imul_nn (1930213/1048576) (1962011/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3801/2048) (15899/1048576) (by norm_num) hx5
  have hc5 : (-1479309117/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-666822947/2500000000) := cos_encl2 _ (3801/2048) (isub (-1479309117/5000000000) (-666822947/2500000000) (imul_py (-351639587/1250000000) (-1406396663/5000000000) pt40.1 hd5.1 (by norm_num)) (imul_px (-72750769/5000000000) (72750769/5000000000) pt40.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (597025481/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9638818363/10000000000) := sin_encl2 _ (3801/2048) (iadd (597025481/625000000) (9638818363/10000000000) (imul_nn (599691343/625000000) (9596164571/10000000000) pt40.2 hd5.1 (by norm_num)) (imul_nx (-1332931/312500000) (1332931/312500000) pt40.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-554784389/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-243867609/2500000000) := imul_px (-554784389/5000000000) (-243867609/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (34934653/100000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (903710031/2500000000) := imul_nn (34934653/100000000) (903710031/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (7330907661/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15148050559/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17098671743/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3508209873/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp35 rp36 h1 h2
  have hx6 : (2148443/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2184101/1048576) := imul_nn (2148443/1048576) (2184101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4231/2048) (17829/1048576) (by norm_num) hx6
  have hc6 : (-2450499333/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-143784009/312500000) := cos_encl2 _ (4231/2048) (isub (-2450499333/5000000000) (-143784009/312500000) (imul_py (-4751386889/10000000000) (-950140013/2000000000) pt41.1 hd6.1 (by norm_num)) (imul_px (-149611777/10000000000) (149611777/10000000000) pt41.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (136203893/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (887989731/1000000000) := sin_encl2 _ (4231/2048) (iadd (136203893/156250000) (887989731/1000000000) (imul_nn (4398918633/5000000000) (2199777299/2500000000) pt41.2 hd6.1 (by norm_num)) (imul_nx (-40394057/5000000000) (40394057/5000000000) pt41.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1644746031/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-300293427/2000000000) := imul_px (-1644746031/10000000000) (-300293427/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (355577909/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1490020387/5000000000) := imul_nn (355577909/1250000000) (1490020387/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (13017069291/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (106613933/78125000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3988659003/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (20521090139/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp61 rp62 h1 h2
  have hx7 : (1166637/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1186003/524288) := imul_nn (1166637/524288) (1186003/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4595/2048) (9683/524288) (by norm_num) hx7
  have hc7 : (-797081919/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6086722933/10000000000) := cos_encl2 _ (4595/2048) (isub (-797081919/1250000000) (-6086722933/10000000000) (imul_py (-3116110297/5000000000) (-6231157691/10000000000) pt42.1 hd7.1 (by norm_num)) (imul_px (-72217379/5000000000) (72217379/5000000000) pt42.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7704013487/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7935551241/10000000000) := sin_encl2 _ (4595/2048) (iadd (7704013487/10000000000) (7935551241/10000000000) (imul_nn (7819115477/10000000000) (7820449251/10000000000) pt42.2 hd7.1 (by norm_num)) (imul_nx (-11510199/1000000000) (11510199/1000000000) pt42.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-60878171/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1803835909/10000000000) := imul_px (-60878171/312500000) (-1803835909/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (456625883/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2424352297/10000000000) := imul_nn (456625883/2000000000) (2424352297/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11068967819/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2368549503/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2222642443/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5736360609/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-4626073249/10000000000) (-1037715733/2500000000) hM hS7 (by norm_num)
  have e2 := imul_nn (25421472941/10000000000) (833564901/312500000) hT hI7 (by norm_num)
  have e3 := icmul (-426147197/312500000) (-12626851363/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (1789672347/2500000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (9896362537/10000000000) := iadd (1789672347/2500000000) (9896362537/10000000000) (iadd (5198849923/2500000000) (225232139/100000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6330065971/5000000000) (13767193987/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-2240765863/2500000000) (-8334909161/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (3196381181/2000000000) (16970466079/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (251535939/625000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (3374175767/5000000000) := isub (251535939/625000000) (3374175767/5000000000) (isub (20995041103/10000000000) (22730257439/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1789672347/2500000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (251535939/625000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (39/64) (5/8) (93/80) (5125527/16777216) (1789672347/2500000000) (251535939/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (9/8) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  rcases le_total t (183/160) with g1 | g1
  · 
    rcases le_total σ (39/64) with g2 | g2
    · 
      exact bx0 σ t h1 g2 h3 g1
    · 
      exact bx1 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (39/64) with g3 | g3
    · 
      exact bx2 σ t h1 g3 g1 h4
    · 
      exact bx3 σ t g3 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (19/32) ≤ s.re → s.re ≤ (5/8) → (9/8) ≤ |s.im| → |s.im| ≤ (93/80) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c88
end EM

#print axioms EM.RB_T120_c88.zeta_ne_zero_rect
