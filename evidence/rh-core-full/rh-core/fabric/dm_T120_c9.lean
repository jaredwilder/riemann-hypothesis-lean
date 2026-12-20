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

namespace RB_T120_c9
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

theorem pt0 : ((1111839127/1250000000) ≤ Real.cos (243/512) ∧ Real.cos (243/512) ≤ (8894713017/10000000000)) ∧ ((4569910323/10000000000) ≤ Real.sin (243/512) ∧ Real.sin (243/512) ≤ (1142477581/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1825890371/2500000000) ≤ Real.cos (385/512) ∧ Real.cos (385/512) ≤ (1460712297/2000000000)) ∧ ((1707666347/2500000000) ≤ Real.sin (385/512) ∧ Real.sin (385/512) ≤ (6830665389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((45524631/78125000) ≤ Real.cos (1943/2048) ∧ Real.cos (1943/2048) ≤ (5827152769/10000000000)) ∧ ((4063381923/5000000000) ≤ Real.sin (1943/2048) ∧ Real.sin (1943/2048) ≤ (8126763847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((8835981359/10000000000) ≤ Real.cos (499/1024) ∧ Real.cos (499/1024) ≤ (110449767/125000000)) ∧ ((4682460187/10000000000) ≤ Real.sin (499/1024) ∧ Real.sin (499/1024) ≤ (1170615047/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt10 : ((7161953521/10000000000) ≤ Real.cos (791/1024) ∧ Real.cos (791/1024) ≤ (3580976761/5000000000)) ∧ ((6978998621/10000000000) ≤ Real.sin (791/1024) ∧ Real.sin (791/1024) ≤ (3489499311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt11 : ((5614913317/10000000000) ≤ Real.cos (499/512) ∧ Real.cos (499/512) ≤ (2807456659/5000000000)) ∧ ((8274826187/10000000000) ≤ Real.sin (499/512) ∧ Real.sin (499/512) ≤ (2068706547/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt12 : ((1773105159/2000000000) ≤ Real.cos (985/2048) ∧ Real.cos (985/2048) ≤ (2216381449/2500000000)) ∧ ((4626278457/10000000000) ≤ Real.sin (985/2048) ∧ Real.sin (985/2048) ≤ (2313139229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((3616568877/5000000000) ≤ Real.cos (1561/2048) ∧ Real.cos (1561/2048) ≤ (1446627551/2000000000)) ∧ ((863149377/1250000000) ≤ Real.sin (1561/2048) ∧ Real.sin (1561/2048) ≤ (6905195017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((228780381/400000000) ≤ Real.cos (985/1024) ∧ Real.cos (985/1024) ≤ (2859754763/5000000000)) ∧ ((8202878201/10000000000) ≤ Real.sin (985/1024) ∧ Real.sin (985/1024) ≤ (4101439101/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((8773483627/10000000000) ≤ Real.cos (1025/2048) ∧ Real.cos (1025/2048) ≤ (2193370907/2500000000)) ∧ ((959707977/2000000000) ≤ Real.sin (1025/2048) ∧ Real.sin (1025/2048) ≤ (2399269943/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt22 : ((3508666779/5000000000) ≤ Real.cos (203/256) ∧ Real.cos (203/256) ≤ (7017333559/10000000000)) ∧ ((7124396797/10000000000) ≤ Real.sin (203/256) ∧ Real.sin (203/256) ≤ (3562198399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt23 : ((5398913669/10000000000) ≤ Real.cos (2049/2048) ∧ Real.cos (2049/2048) ≤ (539891367/1000000000)) ∧ ((8417347039/10000000000) ≤ Real.sin (2049/2048) ∧ Real.sin (2049/2048) ≤ (52608419/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((795705563/2000000000) ≤ Real.cos (2379/2048) ∧ Real.cos (2379/2048) ≤ (497315977/1250000000)) ∧ ((4587246353/5000000000) ≤ Real.sin (2379/2048) ∧ Real.sin (2379/2048) ≤ (9174492707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((4355929647/5000000000) ≤ Real.cos (1051/2048) ∧ Real.cos (1051/2048) ≤ (1742371859/2000000000)) ∧ ((2454766161/5000000000) ≤ Real.sin (1051/2048) ∧ Real.sin (1051/2048) ≤ (4909532323/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((1373952483/2000000000) ≤ Real.cos (833/1024) ∧ Real.cos (833/1024) ≤ (429360151/625000000)) ∧ ((454174923/625000000) ≤ Real.sin (833/1024) ∧ Real.sin (833/1024) ≤ (7266798769/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((5175120987/10000000000) ≤ Real.cos (2103/2048) ∧ Real.cos (2103/2048) ≤ (1293780247/2500000000)) ∧ ((8556758893/10000000000) ≤ Real.sin (2103/2048) ∧ Real.sin (2103/2048) ≤ (4278379447/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((3699003823/10000000000) ≤ Real.cos (2441/2048) ∧ Real.cos (2441/2048) ≤ (231187739/625000000)) ∧ ((9290714219/10000000000) ≤ Real.sin (2441/2048) ∧ Real.sin (2441/2048) ≤ (464535711/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((8742847597/10000000000) ≤ Real.cos (519/1024) ∧ Real.cos (519/1024) ≤ (4371423799/5000000000)) ∧ ((606766737/1250000000) ≤ Real.sin (519/1024) ∧ Real.sin (519/1024) ≤ (4854133897/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((3471956517/5000000000) ≤ Real.cos (1645/2048) ∧ Real.cos (1645/2048) ≤ (1388782607/2000000000)) ∧ ((7195976081/10000000000) ≤ Real.sin (1645/2048) ∧ Real.sin (1645/2048) ≤ (3597988041/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((2643738411/5000000000) ≤ Real.cos (519/512) ∧ Real.cos (519/512) ≤ (5287476823/10000000000)) ∧ ((339511623/400000000) ≤ Real.sin (519/512) ∧ Real.sin (519/512) ≤ (530486911/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((383920563/1000000000) ≤ Real.cos (1205/1024) ∧ Real.cos (1205/1024) ≤ (3839205631/10000000000)) ∧ ((2308415313/2500000000) ≤ Real.sin (1205/1024) ∧ Real.sin (1205/1024) ≤ (9233661253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp35 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((644483549/2500000000) ≤ Real.cos (2683/2048) ∧ Real.cos (2683/2048) ≤ (2577934197/10000000000)) ∧ ((9662000583/10000000000) ≤ Real.sin (2683/2048) ∧ Real.sin (2683/2048) ≤ (1207750073/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((737028303/5000000000) ≤ Real.cos (1457/1024) ∧ Real.cos (1457/1024) ≤ (1474056607/10000000000)) ∧ ((24726903/25000000) ≤ Real.sin (1457/1024) ∧ Real.sin (1457/1024) ≤ (9890761201/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((502673209/10000000000) ≤ Real.cos (1557/1024) ∧ Real.cos (1557/1024) ≤ (50267321/1000000000)) ∧ ((9987357991/10000000000) ≤ Real.sin (1557/1024) ∧ Real.sin (1557/1024) ≤ (1248419749/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (27/40) ≤ t) (h4 : t ≤ (111/160)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (27/40) ≤ t ∧ t ≤ (111/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (490601/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (504727/1048576) := imul_nn (490601/1048576) (504727/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (243/512) (7063/1048576) (by norm_num) hx2
  have hc2 : (1107966153/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8925495027/10000000000) := cos_encl2 _ (243/512) (isub (1107966153/1250000000) (8925495027/10000000000) (imul_nn (4447255617/5000000000) (8894713017/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-3078201/1000000000) (3078201/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1127473407/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1157455837/2500000000) := sin_encl2 _ (243/512) (iadd (1127473407/2500000000) (1157455837/2500000000) (imul_nn (1142451663/2500000000) (1142477581/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-936141/156250000) (936141/156250000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6133299907/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1577819887/2500000000) := imul_nn (6133299907/10000000000) (1577819887/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (624128501/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3273780257/10000000000) := imul_nn (624128501/2000000000) (3273780257/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16133299907/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4077819887/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (624128501/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3273780257/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (777585/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (799375/1048576) := imul_nn (777585/1048576) (799375/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (385/512) (10895/1048576) (by norm_num) hx3
  have hc3 : (7232194707/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7374534023/10000000000) := cos_encl2 _ (385/512) (isub (7232194707/10000000000) (7374534023/10000000000) (imul_nn (1460633449/2000000000) (1460712297/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-35486269/5000000000) (35486269/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6754410613/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6906551451/10000000000) := sin_encl2 _ (385/512) (iadd (6754410613/10000000000) (6906551451/10000000000) (imul_nn (273211867/400000000) (6830665389/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-37943031/5000000000) (37943031/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4034589333/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2128845223/5000000000) := imul_nn (4034589333/10000000000) (2128845223/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3768050241/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3987500503/10000000000) := imul_nn (3768050241/10000000000) (3987500503/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (504197231/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10284484997/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3444346373/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (181532019/250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (245293/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (252115/262144) := imul_nn (245293/262144) (252115/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1943/2048) (3411/262144) (by norm_num) hx4
  have hc4 : (5720914567/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5932897671/10000000000) := cos_encl2 _ (1943/2048) (isub (5720914567/10000000000) (5932897671/10000000000) (imul_nn (5826659469/10000000000) (5827152769/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-52872451/5000000000) (52872451/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1610050671/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1640517273/2000000000) := sin_encl2 _ (1943/2048) (iadd (1610050671/2000000000) (1640517273/2000000000) (imul_nn (8126075873/10000000000) (8126763847/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-37911259/5000000000) (37911259/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (684795603/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2966449543/10000000000) := imul_nn (684795603/2500000000) (2966449543/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (963618323/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4101294161/10000000000) := imul_nn (963618323/2500000000) (4101294161/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (5726767913/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (23535419537/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5371583019/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (11362574921/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-11767709769/10000000000) (-2684422459/2500000000) hM hS4 (by norm_num)
  have e2 := imul_nn (290065483/400000000) (492674147/625000000) hT hI4 (by norm_num)
  have e3 := icmul (684795603/625000000) (2966449543/2500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (3220328477/5000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (281590459/312500000) := iadd (3220328477/5000000000) (281590459/312500000) (iadd (-2258036347/5000000000) (-713725871/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3092454673/2000000000) (2040962163/1250000000) hT hS4 (by norm_num)
  have f2 := imul_py (-5681287461/10000000000) (-125896477/250000000) hM hI4 (by norm_num)
  have f3 := icmul (963618323/625000000) (4101294161/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (4092955801/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (6591091597/10000000000) := isub (4092955801/10000000000) (6591091597/10000000000) (isub (4099626489/2000000000) (4401796953/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3220328477/5000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4092955801/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (111/160) (4194305/8388608) (3220328477/5000000000) (4092955801/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (111/160) ≤ t) (h4 : t ≤ (57/80)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (111/160) ≤ t ∧ t ≤ (57/80) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (252047/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (258929/524288) := imul_nn (252047/524288) (258929/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (499/1024) (3441/524288) (by norm_num) hx2
  have hc2 : (8805059191/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8866713221/10000000000) := cos_encl2 _ (499/1024) (isub (8805059191/10000000000) (8866713221/10000000000) (imul_nn (2208947763/2500000000) (110449767/125000000) pt9.1 hd2.1 (by norm_num)) (imul_px (-30731861/10000000000) (30731861/10000000000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2312183571/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4740452383/10000000000) := sin_encl2 _ (499/1024) (iadd (2312183571/5000000000) (4740452383/10000000000) (imul_nn (4682359337/10000000000) (1170615047/2500000000) pt9.2 hd2.1 (by norm_num)) (imul_px (-11598439/2000000000) (11598439/2000000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6092702897/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1567428631/2500000000) := imul_nn (6092702897/10000000000) (1567428631/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (3199853001/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3352006817/10000000000) := imul_nn (3199853001/10000000000) (3352006817/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16092702897/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4067428631/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3199853001/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3352006817/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (799183/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (820785/1048576) := imul_nn (799183/1048576) (820785/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (791/1024) (10801/1048576) (by norm_num) hx3
  have hc3 : (7089685441/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7233841649/10000000000) := cos_encl2 _ (791/1024) (isub (7089685441/10000000000) (7233841649/10000000000) (imul_nn (111899587/156250000) (3580976761/5000000000) pt10.1 hd3.1 (by norm_num)) (imul_px (-71888127/10000000000) (71888127/10000000000) pt10.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1380971139/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7052771301/10000000000) := sin_encl2 _ (791/1024) (iadd (1380971139/2000000000) (7052771301/10000000000) (imul_nn (3489314187/5000000000) (3489499311/5000000000) pt10.2 hd3.1 (by norm_num)) (imul_px (-73772679/10000000000) (73772679/10000000000) pt10.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3955088381/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2088230821/5000000000) := imul_nn (3955088381/10000000000) (2088230821/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (962994577/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2035960299/5000000000) := imul_nn (962994577/2500000000) (2035960299/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (10023895639/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10223088083/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7051831309/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1484785483/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1008189/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1035715/1048576) := imul_nn (1008189/1048576) (1035715/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (499/512) (13763/1048576) (by norm_num) hx4
  have hc4 : (5505819091/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1430880971/2500000000) := cos_encl2 _ (499/512) (isub (5505819091/10000000000) (1430880971/2500000000) (imul_nn (5614429657/10000000000) (2807456659/5000000000) pt11.1 hd4.1 (by norm_num)) (imul_px (-54305283/5000000000) (54305283/5000000000) pt11.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8200415313/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4174262141/5000000000) := sin_encl2 _ (499/512) (iadd (8200415313/10000000000) (4174262141/5000000000) (imul_nn (8274113407/10000000000) (2068706547/2500000000) pt11.2 hd4.1 (by norm_num)) (imul_px (-36849047/5000000000) (36849047/5000000000) pt11.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1318097189/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (22894101/80000000) := imul_nn (1318097189/5000000000) (22894101/80000000) hp4 hc4 (by norm_num)
  have hi4 : (3926371061/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4174263137/10000000000) := imul_nn (3926371061/10000000000) (4174263137/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2835498207/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (23307938791/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1097820237/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1449773819/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-2913492349/2500000000) (-2658279569/2500000000) hM hS4 (by norm_num)
  have e2 := imul_nn (3808063947/5000000000) (8263710769/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (1318097189/1250000000) (22894101/20000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (650693601/1000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (9077642993/10000000000) := iadd (650693601/1000000000) (9077642993/10000000000) (iadd (-2018920751/5000000000) (-2369407507/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1967126881/1250000000) (16606906389/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-1449773819/2500000000) (-128650809/250000000) hM hI4 (by norm_num)
  have f3 := icmul (3926371061/2500000000) (4174263137/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (209299743/500000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (6700517421/10000000000) := isub (209299743/500000000) (6700517421/10000000000) (isub (1305190463/625000000) (4481200333/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (650693601/1000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (209299743/500000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (57/80) (4194305/8388608) (650693601/1000000000) (209299743/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/40) ≤ t) (h4 : t ≤ (57/80)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (27/40) ≤ t ∧ t ≤ (57/80) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2 : (490601/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (518039/1048576) := imul_nn (490601/1048576) (518039/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (985/2048) (13719/1048576) (by norm_num) hx2
  have hc2 : (1100529911/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2231513379/2500000000) := cos_encl2 _ (985/2048) (isub (1100529911/1250000000) (2231513379/2500000000) (imul_nn (277023969/312500000) (2216381449/2500000000) pt12.1 hd2.1 (by norm_num)) (imul_px (-1513193/250000000) (1513193/250000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4509890767/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (296391887/625000000) := sin_encl2 _ (985/2048) (iadd (4509890767/10000000000) (296391887/625000000) (imul_nn (4625882501/10000000000) (2313139229/5000000000) pt12.2 hd2.1 (by norm_num)) (imul_px (-57995867/5000000000) (57995867/5000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (745199177/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6176428161/10000000000) := imul_nn (745199177/1250000000) (6176428161/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (305377151/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (820359499/2500000000) := imul_nn (305377151/1000000000) (820359499/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1995199177/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16176428161/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (305377151/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (820359499/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3 : (777585/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (820879/1048576) := imul_nn (777585/1048576) (820879/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1561/2048) (21647/1048576) (by norm_num) hx3
  have hc3 : (7089044291/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7375689899/10000000000) := cos_encl2 _ (1561/2048) (isub (7089044291/10000000000) (7375689899/10000000000) (imul_nn (1446319287/2000000000) (1446627551/2000000000) pt15.1 hd3.1 (by norm_num)) (imul_px (-8909509/625000000) (8909509/625000000) pt15.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6754401323/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7054517273/10000000000) := sin_encl2 _ (1561/2048) (iadd (6754401323/10000000000) (7054517273/10000000000) (imul_nn (6903723579/10000000000) (6905195017/10000000000) pt15.2 hd3.1 (by norm_num)) (imul_px (-9332641/625000000) (9332641/625000000) pt15.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (477657823/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2057321249/5000000000) := imul_nn (477657823/1250000000) (2057321249/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1820438693/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3935471389/10000000000) := imul_nn (1820438693/5000000000) (3935471389/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2472857/1250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20291070659/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (104603889/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1443381877/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4 : (981203/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1036077/1048576) := imul_nn (981203/1048576) (1036077/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (985/1024) (27437/1048576) (by norm_num) hx4
  have hc4 : (550291537/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (92721027/156250000) := cos_encl2 _ (985/1024) (isub (550291537/1000000000) (92721027/156250000) (imul_nn (1429387893/2500000000) (2859754763/5000000000) pt18.1 hd4.1 (by norm_num)) (imul_px (-107318101/5000000000) (107318101/5000000000) pt18.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (503150853/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8352534673/10000000000) := sin_encl2 _ (985/1024) (iadd (503150853/625000000) (8352534673/10000000000) (imul_nn (8200070119/10000000000) (4101439101/5000000000) pt18.2 hd4.1 (by norm_num)) (imul_px (-149656471/10000000000) (149656471/10000000000) pt18.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2523097017/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2841279579/10000000000) := imul_nn (2523097017/10000000000) (2841279579/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (738225951/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3999208527/10000000000) := imul_nn (738225951/2000000000) (3999208527/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (22305953017/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11566175119/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10385778651/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1402014739/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-433731567/400000000) (-2439713611/2500000000) hM hS4 (by norm_num)
  have e2 := imul_nn (7010400589/10000000000) (7991484013/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (2523097017/2500000000) (2841279579/2500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (3129749741/5000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (1919549577/2000000000) := iadd (3129749741/5000000000) (1919549577/2000000000) (iadd (-1916444293/5000000000) (-1767370431/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7528259143/5000000000) (3296359909/2000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-657194409/1250000000) (-4543778159/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (738225951/500000000) (3999208527/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (3603462337/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (6974835797/10000000000) := isub (3603462337/10000000000) (6974835797/10000000000) (isub (3920059289/2000000000) (21739354817/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3129749741/5000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3603462337/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (17/32) (9/16) (57/80) (8032961/16777216) (3129749741/5000000000) (3603462337/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (57/80) ≤ t) (h4 : t ≤ (117/160)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57/80) ≤ t ∧ t ≤ (117/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (517857/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (531743/1048576) := imul_nn (517857/1048576) (531743/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1025/2048) (6943/1048576) (by norm_num) hx2
  have hc2 : (8741518437/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2201314123/2500000000) := cos_encl2 _ (1025/2048) (isub (8741518437/10000000000) (2201314123/2500000000) (imul_nn (8773291301/10000000000) (2193370907/2500000000) pt21.1 hd2.1 (by norm_num)) (imul_px (-496451/156250000) (496451/156250000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2370171147/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4856632287/10000000000) := sin_encl2 _ (1025/2048) (iadd (2370171147/5000000000) (4856632287/10000000000) (imul_nn (959686939/2000000000) (2399269943/5000000000) pt21.2 hd2.1 (by norm_num)) (imul_px (-58092401/10000000000) (58092401/10000000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6048735567/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1556564511/2500000000) := imul_nn (6048735567/10000000000) (1556564511/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (3280102563/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1717079217/5000000000) := imul_nn (3280102563/10000000000) (1717079217/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (16048735567/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4056564511/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3280102563/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1717079217/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (820591/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (842385/1048576) := imul_nn (820591/1048576) (842385/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (203/256) (10897/1048576) (by norm_num) hx3
  have hc3 : (6942916551/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3545685819/5000000000) := cos_encl2 _ (203/256) (isub (6942916551/10000000000) (3545685819/5000000000) (imul_nn (701695463/1000000000) (7017333559/10000000000) pt22.1 hd3.1 (by norm_num)) (imul_px (-74038079/10000000000) (74038079/10000000000) pt22.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7051086631/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1439464451/2000000000) := sin_encl2 _ (203/256) (iadd (7051086631/10000000000) (1439464451/2000000000) (imul_nn (890501511/1250000000) (3562198399/5000000000) pt22.2 hd3.1 (by norm_num)) (imul_px (-72925457/10000000000) (72925457/10000000000) pt22.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3873211133/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4094206519/10000000000) := imul_nn (3873211133/10000000000) (4094206519/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (78671109/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2077688577/5000000000) := imul_nn (78671109/200000000) (2077688577/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (199219467/100000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20320464563/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7213658013/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1897383897/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1035205/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1062971/1048576) := imul_nn (1035205/1048576) (1062971/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2049/2048) (13883/1048576) (by norm_num) hx4
  have hc4 : (5286995969/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5510358171/10000000000) := cos_encl2 _ (2049/2048) (isub (5286995969/10000000000) (5510358171/10000000000) (imul_nn (539844047/1000000000) (539891367/1000000000) pt23.1 hd4.1 (by norm_num)) (imul_px (-111444501/10000000000) (111444501/10000000000) pt23.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8345128419/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1697765581/2000000000) := sin_encl2 _ (2049/2048) (iadd (8345128419/10000000000) (1697765581/2000000000) (imul_nn (2104152321/2500000000) (52608419/62500000) pt23.2 hd4.1 (by norm_num)) (imul_px (-14296173/2000000000) (14296173/2000000000) pt23.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2531421541/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2755179743/10000000000) := imul_nn (2531421541/10000000000) (2755179743/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (3995659911/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (848882993/2000000000) := imul_nn (3995659911/10000000000) (848882993/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (22453368241/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11537822153/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2802329481/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (11833950553/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp25 rp26 h1 h2
  have hx5 : (1202025/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1234071/1048576) := imul_nn (1202025/1048576) (1234071/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2379/2048) (16023/1048576) (by norm_num) hx5
  have hc5 : (3837870433/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4118720703/10000000000) := cos_encl2 _ (2379/2048) (isub (3837870433/10000000000) (4118720703/10000000000) (imul_nn (99451583/250000000) (497315977/1250000000) pt24.1 hd5.1 (by norm_num)) (imul_px (-140192887/10000000000) (140192887/10000000000) pt24.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9112626797/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9235287491/10000000000) := sin_encl2 _ (2379/2048) (iadd (9112626797/10000000000) (9235287491/10000000000) (imul_nn (9173421581/10000000000) (9174492707/10000000000) pt24.2 hd5.1 (by norm_num)) (imul_px (-1899837/312500000) (1899837/312500000) pt24.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1632158461/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1841948609/10000000000) := imul_nn (1632158461/10000000000) (1841948609/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (484423953/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4130147727/10000000000) := imul_nn (484423953/1250000000) (4130147727/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (12042763351/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4983518583/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3771177387/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (399102457/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-6229398229/5000000000) (-11290090641/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (167935243/156250000) (2918436717/2500000000) hT hI5 (by norm_num)
  have e3 := icmul (1632158461/2000000000) (1841948609/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (6449851399/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (1199174909/1250000000) := iadd (6449851399/10000000000) (1199174909/1250000000) (iadd (-855470453/5000000000) (383656227/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (686437511/400000000) (911049491/500000000) hT hS5 (by norm_num)
  have f2 := imul_py (-399102457/500000000) (-8838697/12500000) hM hI5 (by norm_num)
  have f3 := icmul (484423953/250000000) (4130147727/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (179057837/500000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (170652021/250000000) := isub (179057837/500000000) (170652021/250000000) (isub (193855163/80000000) (327537987/125000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6449851399/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (179057837/500000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (17/32) (117/160) (3751501/8388608) (6449851399/10000000000) (179057837/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (117/160) ≤ t) (h4 : t ≤ (3/4)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (117/160) ≤ t ∧ t ≤ (3/4) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (265555/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (272557/524288) := imul_nn (265555/524288) (272557/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1051/2048) (3501/524288) (by norm_num) hx2
  have hc2 : (8678881031/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2186160831/2500000000) := cos_encl2 _ (1051/2048) (isub (8678881031/10000000000) (2186160831/2500000000) (imul_nn (435583253/500000000) (1742371859/2000000000) pt27.1 hd2.1 (by norm_num)) (imul_px (-32784029/10000000000) (32784029/10000000000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (485124831/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7948331/16000000) := sin_encl2 _ (1051/2048) (iadd (485124831/1000000000) (7948331/16000000) (imul_nn (2454711431/5000000000) (4909532323/10000000000) pt27.2 hd2.1 (by norm_num)) (imul_px (-7271819/1250000000) (7271819/1250000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3002696657/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1545849513/2500000000) := imul_nn (3002696657/5000000000) (1545849513/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (3356844513/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3512700047/10000000000) := imul_nn (3356844513/10000000000) (3512700047/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (8002696657/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4045849513/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3356844513/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3512700047/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (52625/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (53999/65536) := imul_nn (52625/65536) (53999/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (833/1024) (687/65536) (by norm_num) hx3
  have hc3 : (6793208647/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (868242341/1250000000) := cos_encl2 _ (833/1024) (isub (6793208647/10000000000) (868242341/1250000000) (imul_nn (6869384959/10000000000) (429360151/625000000) pt28.1 hd3.1 (by norm_num)) (imul_px (-9522039/1250000000) (9522039/1250000000) pt28.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7194385233/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7338813033/10000000000) := sin_encl2 _ (833/1024) (iadd (7194385233/10000000000) (7338813033/10000000000) (imul_nn (7266399497/10000000000) (7266798769/10000000000) pt28.2 hd3.1 (by norm_num)) (imul_px (-9001783/1250000000) (9001783/1250000000) pt28.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (473711789/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (802048153/2000000000) := imul_nn (473711789/1250000000) (802048153/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (802699349/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4237066917/10000000000) := imul_nn (802699349/2000000000) (4237066917/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (9897543813/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20193638817/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3685170629/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1937441741/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (531485/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (545251/524288) := imul_nn (531485/524288) (545251/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2103/2048) (6883/524288) (by norm_num) hx4
  have hc4 : (5062339483/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5287456521/10000000000) := cos_encl2 _ (2103/2048) (isub (5062339483/10000000000) (5287456521/10000000000) (imul_nn (646834377/1250000000) (1293780247/2500000000) pt29.1 hd4.1 (by norm_num)) (imul_px (-112335533/10000000000) (112335533/10000000000) pt29.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1697616213/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1724939867/2000000000) := sin_encl2 _ (2103/2048) (iadd (1697616213/2000000000) (1724939867/2000000000) (imul_nn (4278010753/5000000000) (4278379447/5000000000) pt29.2 hd4.1 (by norm_num)) (imul_px (-67940441/10000000000) (67940441/10000000000) pt29.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2423855681/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2643728891/10000000000) := imul_nn (2423855681/10000000000) (2643728891/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4064105851/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (539043837/1250000000) := imul_nn (4064105851/10000000000) (539043837/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (22218943307/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5709341927/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11434447109/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (603105883/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp25 rp26 h1 h2
  have hx5 : (616935/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (632857/524288) := imul_nn (616935/524288) (632857/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2441/2048) (7961/524288) (by norm_num) hx5
  have hc5 : (1778751723/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (480009721/1250000000) := cos_encl2 _ (2441/2048) (isub (1778751723/5000000000) (480009721/1250000000) (imul_nn (369857739/1000000000) (231187739/625000000) pt30.1 hd5.1 (by norm_num)) (imul_px (-17634243/1250000000) (17634243/1250000000) pt30.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4616737997/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9346881383/10000000000) := sin_encl2 _ (2441/2048) (iadd (4616737997/5000000000) (9346881383/10000000000) (imul_nn (9289643157/10000000000) (464535711/500000000) pt30.2 hd5.1 (by norm_num)) (imul_px (-56167163/10000000000) (56167163/10000000000) pt30.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (756462399/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (429333913/2500000000) := imul_nn (756462399/5000000000) (429333913/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (1963393011/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1045013513/2500000000) := imul_nn (1963393011/5000000000) (1045013513/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (4746373621/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9591681/3906250) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (15361233131/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (253783933/156250000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-9591681/7812500) (-5562156587/5000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (11232901727/10000000000) (761351799/625000000) hT hI5 (by norm_num)
  have e3 := icmul (756462399/1000000000) (429333913/500000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (6520174037/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (964399387/1000000000) := iadd (6520174037/10000000000) (964399387/1000000000) (iadd (-1044449953/10000000000) (105731561/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17353928551/10000000000) (28775043/15625000) hT hS5 (by norm_num)
  have f2 := imul_py (-253783933/312500000) (-720057803/1000000000) hM hI5 (by norm_num)
  have f3 := icmul (1963393011/1000000000) (1045013513/500000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (3654236321/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (3451591633/5000000000) := isub (3654236321/10000000000) (3451591633/5000000000) (isub (24554506581/10000000000) (829284793/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6520174037/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3654236321/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (17/32) (3/4) (3751501/8388608) (6520174037/10000000000) (3654236321/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (57/80) ≤ t) (h4 : t ≤ (3/4)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57/80) ≤ t ∧ t ≤ (3/4) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2 : (258899/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (272557/524288) := imul_nn (258899/524288) (272557/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (519/1024) (6829/524288) (by norm_num) hx2
  have hc2 : (8678879477/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (880607407/1000000000) := cos_encl2 _ (519/1024) (isub (8678879477/10000000000) (880607407/1000000000) (imul_nn (8742105949/10000000000) (4371423799/5000000000) pt31.1 hd2.1 (by norm_num)) (imul_px (-7903309/1250000000) (7903309/1250000000) pt31.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1184961013/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4968011969/10000000000) := sin_encl2 _ (519/1024) (iadd (1184961013/2500000000) (4968011969/10000000000) (imul_nn (1213430531/2500000000) (4854133897/10000000000) pt31.2 hd2.1 (by norm_num)) (imul_px (-14234759/1250000000) (14234759/1250000000) pt31.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1469177207/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1523351943/2500000000) := imul_nn (1469177207/2500000000) (1523351943/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (128379169/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3437641167/10000000000) := imul_nn (128379169/400000000) (3437641167/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3969177207/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4023351943/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (128379169/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3437641167/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3 : (51281/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (53999/65536) := imul_nn (51281/65536) (53999/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1645/2048) (1359/65536) (by norm_num) hx3
  have hc3 : (6793199299/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (221660431/312500000) := cos_encl2 _ (1645/2048) (isub (6793199299/10000000000) (221660431/312500000) (imul_nn (867802507/1250000000) (1388782607/2000000000) pt32.1 hd3.1 (by norm_num)) (imul_px (-149220757/10000000000) (149220757/10000000000) pt32.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1410087021/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1467993977/2000000000) := sin_encl2 _ (1645/2048) (iadd (1410087021/2000000000) (1467993977/2000000000) (imul_nn (1798607227/2500000000) (3597988041/5000000000) pt32.2 hd3.1 (by norm_num)) (imul_px (-143993803/10000000000) (143993803/10000000000) pt32.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3661790961/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (395701421/1000000000) := imul_nn (3661790961/10000000000) (395701421/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (1900225387/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (255919721/625000000) := imul_nn (1900225387/5000000000) (255919721/625000000) hp3 hs3 (by norm_num)
  have hS3 : (19538499789/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10025210991/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7009929999/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7532356703/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4 : (1035597/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1090227/1048576) := imul_nn (1035597/1048576) (1090227/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (519/512) (27315/1048576) (by norm_num) hx4
  have hc4 : (5064579159/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5508580491/10000000000) := cos_encl2 _ (519/512) (isub (5064579159/10000000000) (5508580491/10000000000) (imul_nn (5285682827/10000000000) (5287476823/10000000000) pt33.1 hd4.1 (by norm_num)) (imul_px (-55275917/2500000000) (55275917/2500000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8347174011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8625527307/10000000000) := sin_encl2 _ (519/512) (iadd (8347174011/10000000000) (8625527307/10000000000) (imul_nn (4242455371/5000000000) (530486911/625000000) pt33.2 hd4.1 (by norm_num)) (imul_px (-137736731/10000000000) (137736731/10000000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1161059521/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2637518183/10000000000) := imul_nn (1161059521/5000000000) (2637518183/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1913597469/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (64529967/156250000) := imul_nn (1913597469/5000000000) (64529967/156250000) hp4 hs4 (by norm_num)
  have hS4 : (21860618831/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4537588033/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10837124937/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (11662274591/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp35 rp36 h1 h2
  have hx5 : (601063/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (632857/524288) := imul_nn (601063/524288) (632857/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1205/1024) (15897/524288) (by norm_num) hx5
  have hc5 : (3557465841/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2059590297/5000000000) := cos_encl2 _ (1205/1024) (isub (3557465841/10000000000) (2059590297/5000000000) (imul_nn (959360201/2500000000) (3839205631/10000000000) pt34.1 hd5.1 (by norm_num)) (imul_px (-279974963/10000000000) (279974963/10000000000) pt34.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4556503827/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9350070273/10000000000) := sin_encl2 _ (1205/1024) (iadd (4556503827/5000000000) (9350070273/10000000000) (imul_nn (4614708337/5000000000) (9233661253/10000000000) pt34.2 hd5.1 (by norm_num)) (imul_px (-5820451/500000000) (5820451/500000000) pt34.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1438698949/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1751794463/10000000000) := imul_nn (1438698949/10000000000) (1751794463/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3685453389/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (497046711/1250000000) := imul_nn (3685453389/10000000000) (497046711/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (1164965889/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (6109933657/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7261289163/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (15638648279/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-11456125607/10000000000) (-1274181441/1250000000) hM hS5 (by norm_num)
  have e2 := imul_nn (10347337057/10000000000) (1172898621/1000000000) hT hI5 (by norm_num)
  have e3 := icmul (1438698949/2000000000) (1751794463/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (1216941239/2000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (10294506997/10000000000) := iadd (1216941239/2000000000) (10294506997/10000000000) (iadd (-22175771/200000000) (767767341/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8300381959/5000000000) (18329800971/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-7330616381/10000000000) (-6353628017/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (3685453389/2000000000) (497046711/250000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (614504699/2000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (7233150407/10000000000) := isub (614504699/2000000000) (7233150407/10000000000) (isub (4590878387/2000000000) (3207552169/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1216941239/2000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (614504699/2000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (17/32) (9/16) (3/4) (7134971/16777216) (1216941239/2000000000) (614504699/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (27/40) ≤ t) (h4 : t ≤ (57/80)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (27/40) ≤ t ∧ t ≤ (57/80) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp37 rp38 h1 h2
  have hx2 : (490601/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (518039/1048576) := imul_nn (490601/1048576) (518039/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (985/2048) (13719/1048576) (by norm_num) hx2
  have hc2 : (1100529911/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2231513379/2500000000) := cos_encl2 _ (985/2048) (isub (1100529911/1250000000) (2231513379/2500000000) (imul_nn (277023969/312500000) (2216381449/2500000000) pt12.1 hd2.1 (by norm_num)) (imul_px (-1513193/250000000) (1513193/250000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4509890767/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (296391887/625000000) := sin_encl2 _ (985/2048) (iadd (4509890767/10000000000) (296391887/625000000) (imul_nn (4625882501/10000000000) (2313139229/5000000000) pt12.2 hd2.1 (by norm_num)) (imul_px (-57995867/5000000000) (57995867/5000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5708841481/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6044079853/10000000000) := imul_nn (5708841481/10000000000) (6044079853/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2924301651/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1605561723/5000000000) := imul_nn (2924301651/10000000000) (1605561723/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15708841481/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16044079853/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2924301651/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1605561723/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp39 rp40 h1 h2
  have hx3 : (777585/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (820879/1048576) := imul_nn (777585/1048576) (820879/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1561/2048) (21647/1048576) (by norm_num) hx3
  have hc3 : (7089044291/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7375689899/10000000000) := cos_encl2 _ (1561/2048) (isub (7089044291/10000000000) (7375689899/10000000000) (imul_nn (1446319287/2000000000) (1446627551/2000000000) pt15.1 hd3.1 (by norm_num)) (imul_px (-8909509/625000000) (8909509/625000000) pt15.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6754401323/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7054517273/10000000000) := sin_encl2 _ (1561/2048) (iadd (6754401323/10000000000) (7054517273/10000000000) (imul_nn (6903723579/10000000000) (6905195017/10000000000) pt15.2 hd3.1 (by norm_num)) (imul_px (-9332641/625000000) (9332641/625000000) pt15.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1783843527/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (397577759/1000000000) := imul_nn (1783843527/5000000000) (397577759/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (679854411/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (95066333/250000000) := imul_nn (679854411/2000000000) (95066333/250000000) hp3 hs3 (by norm_num)
  have hS3 : (3855305707/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20019857443/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3161786853/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3506888383/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp41 rp42 h1 h2
  have hx4 : (981203/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1036077/1048576) := imul_nn (981203/1048576) (1036077/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (985/1024) (27437/1048576) (by norm_num) hx4
  have hc4 : (550291537/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (92721027/156250000) := cos_encl2 _ (985/1024) (isub (550291537/1000000000) (92721027/156250000) (imul_nn (1429387893/2500000000) (2859754763/5000000000) pt18.1 hd4.1 (by norm_num)) (imul_px (-107318101/5000000000) (107318101/5000000000) pt18.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (503150853/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8352534673/10000000000) := sin_encl2 _ (985/1024) (iadd (503150853/625000000) (8352534673/10000000000) (imul_nn (8200070119/10000000000) (4101439101/5000000000) pt18.2 hd4.1 (by norm_num)) (imul_px (-149656471/10000000000) (149656471/10000000000) pt18.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1156845059/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1360409357/5000000000) := imul_nn (1156845059/5000000000) (1360409357/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3384780839/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1914827651/5000000000) := imul_nn (3384780839/10000000000) (1914827651/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (21590218653/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22740676157/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1941670909/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2710858017/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-9949045819/10000000000) (-4048165997/5000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (6553139317/10000000000) (7725945349/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (1156845059/1250000000) (1360409357/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (585885397/1000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (10512888211/10000000000) := iadd (585885397/1000000000) (10512888211/10000000000) (iadd (-1697953251/5000000000) (-74077329/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1457339759/1000000000) (8101365881/5000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-474400153/1000000000) (-1820316477/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (3384780839/2500000000) (1914827651/1250000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (361926167/1250000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (462975621/625000000) := isub (361926167/1250000000) (462975621/625000000) (isub (1138376909/625000000) (5236683323/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (585885397/1000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (361926167/1250000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (9/16) (5/8) (57/80) (3846195/8388608) (585885397/1000000000) (361926167/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (57/80) ≤ t) (h4 : t ≤ (3/4)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57/80) ≤ t ∧ t ≤ (3/4) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp37 rp38 h1 h2
  have hx2 : (258899/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (272557/524288) := imul_nn (258899/524288) (272557/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (519/1024) (6829/524288) (by norm_num) hx2
  have hc2 : (8678879477/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (880607407/1000000000) := cos_encl2 _ (519/1024) (isub (8678879477/10000000000) (880607407/1000000000) (imul_nn (8742105949/10000000000) (4371423799/5000000000) pt31.1 hd2.1 (by norm_num)) (imul_px (-7903309/1250000000) (7903309/1250000000) pt31.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1184961013/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4968011969/10000000000) := sin_encl2 _ (519/1024) (iadd (1184961013/2500000000) (4968011969/10000000000) (imul_nn (1213430531/2500000000) (4854133897/10000000000) pt31.2 hd2.1 (by norm_num)) (imul_px (-14234759/1250000000) (14234759/1250000000) pt31.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (140688893/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5962838423/10000000000) := imul_nn (140688893/250000000) (5962838423/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (24010999/78125000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3363979501/10000000000) := imul_nn (24010999/78125000) (3363979501/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (390688893/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15962838423/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (24010999/78125000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3363979501/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp39 rp40 h1 h2
  have hx3 : (51281/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (53999/65536) := imul_nn (51281/65536) (53999/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1645/2048) (1359/65536) (by norm_num) hx3
  have hc3 : (6793199299/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (221660431/312500000) := cos_encl2 _ (1645/2048) (isub (6793199299/10000000000) (221660431/312500000) (imul_nn (867802507/1250000000) (1388782607/2000000000) pt32.1 hd3.1 (by norm_num)) (imul_px (-149220757/10000000000) (149220757/10000000000) pt32.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1410087021/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1467993977/2000000000) := sin_encl2 _ (1645/2048) (iadd (1410087021/2000000000) (1467993977/2000000000) (imul_nn (1798607227/2500000000) (3597988041/5000000000) pt32.2 hd3.1 (by norm_num)) (imul_px (-143993803/10000000000) (143993803/10000000000) pt32.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3418797823/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1911734547/5000000000) := imul_nn (3418797823/10000000000) (1911734547/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3548256297/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3956523143/10000000000) := imul_nn (3548256297/10000000000) (3956523143/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (19046353543/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19786307517/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6621664169/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1830125661/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp41 rp42 h1 h2
  have hx4 : (1035597/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1090227/1048576) := imul_nn (1035597/1048576) (1090227/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (519/512) (27315/1048576) (by norm_num) hx4
  have hc4 : (5064579159/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5508580491/10000000000) := cos_encl2 _ (519/512) (isub (5064579159/10000000000) (5508580491/10000000000) (imul_nn (5285682827/10000000000) (5287476823/10000000000) pt33.1 hd4.1 (by norm_num)) (imul_px (-55275917/2500000000) (55275917/2500000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8347174011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8625527307/10000000000) := sin_encl2 _ (519/512) (iadd (8347174011/10000000000) (8625527307/10000000000) (imul_nn (4242455371/5000000000) (530486911/625000000) pt33.2 hd4.1 (by norm_num)) (imul_px (-137736731/10000000000) (137736731/10000000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1064696253/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (19732001/78125000) := imul_nn (1064696253/5000000000) (19732001/78125000) hp4 hc4 (by norm_num)
  have hi4 : (3509553159/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1977411509/5000000000) := imul_nn (3509553159/10000000000) (1977411509/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (21175746049/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4462400729/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (633201083/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5637662831/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp43 rp44 h1 h2
  have hx5 : (601063/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (632857/524288) := imul_nn (601063/524288) (632857/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1205/1024) (15897/524288) (by norm_num) hx5
  have hc5 : (3557465841/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2059590297/5000000000) := cos_encl2 _ (1205/1024) (isub (3557465841/10000000000) (2059590297/5000000000) (imul_nn (959360201/2500000000) (3839205631/10000000000) pt34.1 hd5.1 (by norm_num)) (imul_px (-279974963/10000000000) (279974963/10000000000) pt34.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4556503827/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9350070273/10000000000) := sin_encl2 _ (1205/1024) (iadd (4556503827/5000000000) (9350070273/10000000000) (imul_nn (4614708337/5000000000) (9233661253/10000000000) pt34.2 hd5.1 (by norm_num)) (imul_px (-5820451/500000000) (5820451/500000000) pt34.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (162627631/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1665867061/10000000000) := imul_nn (162627631/1250000000) (1665867061/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3332769813/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1890664141/5000000000) := imul_nn (3332769813/10000000000) (1890664141/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (22476767097/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (11988935353/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (13463987141/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1882081743/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp46 rp47 h1 h2
  have hx6 : (1338295/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1409097/1048576) := imul_nn (1338295/1048576) (1409097/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2683/2048) (35401/1048576) (by norm_num) hx6
  have hc6 : (2250265983/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (726033309/2500000000) := cos_encl2 _ (2683/2048) (isub (2250265983/10000000000) (726033309/2500000000) (imul_nn (1288232511/5000000000) (2577934197/10000000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-326199039/10000000000) (326199039/10000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2392365119/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2437258571/2500000000) := sin_encl2 _ (2683/2048) (iadd (2392365119/2500000000) (2437258571/2500000000) (imul_nn (301765443/312500000) (1207750073/1250000000) pt45.2 hd6.1 (by norm_num)) (imul_px (-870337/100000000) (870337/100000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (734326361/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (265000477/2500000000) := imul_nn (734326361/10000000000) (265000477/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3122789547/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (711674989/2000000000) := imul_nn (3122789547/10000000000) (711674989/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (11605546729/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12518936307/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1036673543/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (18615028889/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7 : (1453609/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1530327/1048576) := imul_nn (1453609/1048576) (1530327/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1457/1024) (38359/1048576) (by norm_num) hx7
  have hc7 : (277811631/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (917940183/5000000000) := cos_encl2 _ (1457/1024) (isub (277811631/2500000000) (917940183/5000000000) (imul_nn (1473070283/10000000000) (1474056607/10000000000) pt48.1 hd7.1 (by norm_num)) (imul_px (-361823759/10000000000) (361823759/10000000000) pt48.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9830219153/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (994468513/1000000000) := sin_encl2 _ (1457/1024) (iadd (9830219153/10000000000) (994468513/1000000000) (imul_nn (4942071541/5000000000) (9890761201/10000000000) pt48.2 hd7.1 (by norm_num)) (imul_px (-53923929/10000000000) (53923929/10000000000) pt48.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (329324401/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (614436419/10000000000) := imul_nn (329324401/10000000000) (614436419/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2913242889/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1664154383/5000000000) := imul_nn (2913242889/10000000000) (1664154383/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (23540417859/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (25652309033/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (19500019577/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4388667531/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp52 rp53 h1 h2
  have hx8 : (388349/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (408835/262144) := imul_nn (388349/262144) (408835/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1557/1024) (10243/262144) (by norm_num) hx8
  have hc8 : (112044007/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (446459339/5000000000) := cos_encl2 _ (1557/1024) (isub (112044007/10000000000) (446459339/5000000000) (imul_nn (20091579/400000000) (50267321/1000000000) pt51.1 hd8.1 (by norm_num)) (imul_px (-97561367/2500000000) (97561367/2500000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (9960092351/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (10006999417/10000000000) := sin_encl2 _ (1557/1024) (iadd (9960092351/10000000000) (10006999417/10000000000) (imul_nn (623733361/625000000) (1248419749/1250000000) pt51.2 hd8.1 (by norm_num)) (imul_px (-785657/400000000) (785657/400000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (15273097/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (277219659/10000000000) := imul_nn (15273097/5000000000) (277219659/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2715387683/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1553409639/5000000000) := imul_nn (2715387683/10000000000) (1553409639/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (23570964053/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6482382173/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1110770363/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (25050156933/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-11344168803/10000000000) (-8839111519/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (1978559709/1250000000) (187876177/100000000) hT hI8 (by norm_num)
  have e3 := icmul (15273097/625000000) (277219659/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (4728678421/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (12166263453/10000000000) := iadd (4728678421/10000000000) (12166263453/10000000000) (iadd (4484308869/10000000000) (9948506181/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16794311887/10000000000) (19447146519/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-10959443659/10000000000) (-4165388861/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (2715387683/1250000000) (1553409639/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (54107077/2000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (4341744357/5000000000) := isub (54107077/2000000000) (4341744357/5000000000) (isub (25125089609/10000000000) (15203295089/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4728678421/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (54107077/2000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (9/16) (5/8) (3/4) (1302183/4194304) (4728678421/10000000000) (54107077/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (27/40) ≤ t) (h4 : t ≤ (3/4)) : ZC σ t := by
  rcases le_total σ (9/16) with g1 | g1
  · 
    rcases le_total t (57/80) with g2 | g2
    · 
      rcases le_total σ (17/32) with g3 | g3
      · 
        rcases le_total t (111/160) with g4 | g4
        · 
          exact bx0 σ t h1 g3 h3 g4
        · 
          exact bx1 σ t h1 g3 g4 g2
      · 
        exact bx2 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (17/32) with g5 | g5
      · 
        rcases le_total t (117/160) with g6 | g6
        · 
          exact bx3 σ t h1 g5 g2 g6
        · 
          exact bx4 σ t h1 g5 g6 h4
      · 
        exact bx5 σ t g5 g1 g2 h4
  · 
    rcases le_total t (57/80) with g7 | g7
    · 
      exact bx6 σ t g1 h2 h3 g7
    · 
      exact bx7 σ t g1 h2 g7 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (5/8) → (27/40) ≤ |s.im| → |s.im| ≤ (3/4) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c9
end EM

#print axioms EM.RB_T120_c9.zeta_ne_zero_rect
