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

namespace RB_T120_c91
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

theorem pt0 : ((6901630153/10000000000) ≤ Real.cos (1657/2048) ∧ Real.cos (1657/2048) ≤ (3450815077/5000000000)) ∧ ((452283707/625000000) ≤ Real.sin (1657/2048) ∧ Real.sin (1657/2048) ≤ (7236539313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 39 64 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 38 64 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((355726773/1250000000) ≤ Real.cos (1313/1024) ∧ Real.cos (1313/1024) ≤ (569162837/2000000000)) ∧ ((9586518743/10000000000) ≤ Real.sin (1313/1024) ∧ Real.sin (1313/1024) ≤ (1198314843/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 39 64 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 38 64 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-236750123/5000000000) ≤ Real.cos (1657/1024) ∧ Real.cos (1657/1024) ≤ (-94700049/2000000000)) ∧ ((1997756717/2000000000) ≤ Real.sin (1657/1024) ∧ Real.sin (1657/1024) ≤ (4994391793/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 39 64 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 38 64 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-189245491/625000000) ≤ Real.cos (3847/2048) ∧ Real.cos (3847/2048) ≤ (-605585571/2000000000)) ∧ ((9530564143/10000000000) ≤ Real.sin (3847/2048) ∧ Real.sin (3847/2048) ≤ (595660259/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 39 64 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 38 64 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2486623139/5000000000) ≤ Real.cos (4283/2048) ∧ Real.cos (4283/2048) ≤ (-4973246277/10000000000)) ∧ ((1735129061/2000000000) ≤ Real.sin (4283/2048) ∧ Real.sin (4283/2048) ≤ (4337822653/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 39 64 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 38 64 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-6447437831/10000000000) ≤ Real.cos (1163/512) ∧ Real.cos (1163/512) ≤ (-644743783/1000000000)) ∧ ((3821993767/5000000000) ≤ Real.sin (1163/512) ∧ Real.sin (1163/512) ≤ (1528797507/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 39 64 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 38 64 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1888803717/2500000000) ≤ Real.cos (4971/2048) ∧ Real.cos (4971/2048) ≤ (-7555214867/10000000000)) ∧ ((1310247737/2000000000) ≤ Real.sin (4971/2048) ∧ Real.sin (4971/2048) ≤ (3275619343/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 39 64 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 38 64 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1371111271/2000000000) ≤ Real.cos (835/1024) ∧ Real.cos (835/1024) ≤ (1713889089/2500000000)) ∧ ((1820050601/2500000000) ≤ Real.sin (835/1024) ∧ Real.sin (835/1024) ≤ (1456040481/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt22 : ((686841759/2500000000) ≤ Real.cos (2647/2048) ∧ Real.cos (2647/2048) ≤ (2747367037/10000000000)) ∧ ((2403798743/2500000000) ≤ Real.sin (2647/2048) ∧ Real.sin (2647/2048) ≤ (9615194973/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt23 : ((-150067353/2500000000) ≤ Real.cos (835/512) ∧ Real.cos (835/512) ≤ (-600269411/10000000000)) ∧ ((9981967573/10000000000) ≤ Real.sin (835/512) ∧ Real.sin (835/512) ≤ (4990983787/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((-3171836943/10000000000) ≤ Real.cos (1939/1024) ∧ Real.cos (1939/1024) ≤ (-1585918471/5000000000)) ∧ ((9483641199/10000000000) ≤ Real.sin (1939/1024) ∧ Real.sin (1939/1024) ≤ (23709103/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt25 : ((-2558291801/5000000000) ≤ Real.cos (4317/2048) ∧ Real.cos (4317/2048) ≤ (-5116583601/10000000000)) ∧ ((8591889911/10000000000) ≤ Real.sin (4317/2048) ∧ Real.sin (4317/2048) ≤ (1073986239/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((-263379101/400000000) ≤ Real.cos (4689/2048) ∧ Real.cos (4689/2048) ≤ (-1646119381/2500000000)) ∧ ((7526264393/10000000000) ≤ Real.sin (4689/2048) ∧ Real.sin (4689/2048) ≤ (3763132197/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((-120026869/156250000) ≤ Real.cos (5011/2048) ∧ Real.cos (5011/2048) ≤ (-1536343923/2000000000)) ∧ ((3201217883/5000000000) ≤ Real.sin (5011/2048) ∧ Real.sin (5011/2048) ≤ (6402435767/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((-4245197437/5000000000) ≤ Real.cos (2647/1024) ∧ Real.cos (2647/1024) ≤ (-8490394873/10000000000)) ∧ ((5283293943/10000000000) ≤ Real.sin (2647/1024) ∧ Real.sin (2647/1024) ≤ (660411743/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp29 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 39 64 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 38 64 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt31 : ((3438427811/5000000000) ≤ Real.cos (13/16) ∧ Real.cos (13/16) ≤ (6876855623/10000000000)) ∧ ((907510819/1250000000) ≤ Real.sin (13/16) ∧ Real.sin (13/16) ≤ (7260086553/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp32 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 40 64 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 39 64 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt34 : ((698570823/2500000000) ≤ Real.cos (2637/2048) ∧ Real.cos (2637/2048) ≤ (2794283293/10000000000)) ∧ ((4800832763/5000000000) ≤ Real.sin (2637/2048) ∧ Real.sin (2637/2048) ≤ (9601665527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp35 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 40 64 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 39 64 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt37 : ((-107379129/2000000000) ≤ Real.cos (3327/2048) ∧ Real.cos (3327/2048) ≤ (-134223911/2500000000)) ∧ ((9985576751/10000000000) ≤ Real.sin (3327/2048) ∧ Real.sin (3327/2048) ≤ (624098547/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp38 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 40 64 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 39 64 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt40 : ((-3102292227/10000000000) ≤ Real.cos (3863/2048) ∧ Real.cos (3863/2048) ≤ (-1551146113/5000000000)) ∧ ((9506617849/10000000000) ≤ Real.sin (3863/2048) ∧ Real.sin (3863/2048) ≤ (190132357/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp41 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 40 64 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 39 64 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt43 : ((-4036071/8000000) ≤ Real.cos (1075/512) ∧ Real.cos (1075/512) ≤ (-5045088749/10000000000)) ∧ ((4317032531/5000000000) ≤ Real.sin (1075/512) ∧ Real.sin (1075/512) ≤ (8634065063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp44 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 40 64 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 39 64 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt46 : ((-6514371427/10000000000) ≤ Real.cos (2335/1024) ∧ Real.cos (2335/1024) ≤ (-3257185713/5000000000)) ∧ ((1896756523/2500000000) ≤ Real.sin (2335/1024) ∧ Real.sin (2335/1024) ≤ (7587026093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp47 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 40 64 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 39 64 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt49 : ((-7618830533/10000000000) ≤ Real.cos (4991/2048) ∧ Real.cos (4991/2048) ≤ (-1904707633/2500000000)) ∧ ((6477146077/10000000000) ≤ Real.sin (4991/2048) ∧ Real.sin (4991/2048) ≤ (3238573039/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp50 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 40 64 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((8:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4724977/16777216) :=
  rpow_hi 8 (by norm_num) (39/64) 39 64 (4724977/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt52 : ((-2108943769/2500000000) ≤ Real.cos (5273/2048) ∧ Real.cos (5273/2048) ≤ (-337431003/400000000)) ∧ ((5370074383/10000000000) ≤ Real.sin (5273/2048) ∧ Real.sin (5273/2048) ≤ (335629649/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp53 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 40 64 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((9:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4397731/16777216) :=
  rpow_hi 9 (by norm_num) (39/64) 39 64 (4397731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt55 : ((3402814777/5000000000) ≤ Real.cos (421/512) ∧ Real.cos (421/512) ≤ (1361125911/2000000000)) ∧ ((7326896093/10000000000) ≤ Real.sin (421/512) ∧ Real.sin (421/512) ≤ (3663448047/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((165539439/625000000) ≤ Real.cos (667/512) ∧ Real.cos (667/512) ≤ (105945241/400000000)) ∧ ((2410715061/2500000000) ≤ Real.sin (667/512) ∧ Real.sin (667/512) ≤ (1928572049/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-18295291/250000000) ≤ Real.cos (3367/2048) ∧ Real.cos (3367/2048) ≤ (-731811639/10000000000)) ∧ ((4986593319/5000000000) ≤ Real.sin (3367/2048) ∧ Real.sin (3367/2048) ≤ (9973186639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-207188707/625000000) ≤ Real.cos (3909/2048) ∧ Real.cos (3909/2048) ≤ (-3315019311/10000000000)) ∧ ((9434545403/10000000000) ≤ Real.sin (3909/2048) ∧ Real.sin (3909/2048) ≤ (2358636351/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-1315665837/2500000000) ≤ Real.cos (17/8) ∧ Real.cos (17/8) ≤ (-5262663347/10000000000)) ∧ ((4251598949/5000000000) ≤ Real.sin (17/8) ∧ Real.sin (17/8) ≤ (8503197899/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-6719368137/10000000000) ≤ Real.cos (2363/1024) ∧ Real.cos (2363/1024) ≤ (-839921017/1250000000)) ∧ ((462880299/625000000) ≤ Real.sin (2363/1024) ∧ Real.sin (2363/1024) ≤ (1481216957/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((-1561058823/2000000000) ≤ Real.cos (5051/2048) ∧ Real.cos (5051/2048) ≤ (-3902647057/5000000000)) ∧ ((625119059/1000000000) ≤ Real.sin (5051/2048) ∧ Real.sin (5051/2048) ≤ (6251190591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-2149860973/2500000000) ≤ Real.cos (5337/2048) ∧ Real.cos (5337/2048) ≤ (-8599443891/10000000000)) ∧ ((5103877423/10000000000) ≤ Real.sin (5337/2048) ∧ Real.sin (5337/2048) ≤ (318992339/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-4584336363/5000000000) ≤ Real.cos (5593/2048) ∧ Real.cos (5593/2048) ≤ (-366746909/400000000)) ∧ ((3991921899/10000000000) ≤ Real.sin (5593/2048) ∧ Real.sin (5593/2048) ≤ (39919219/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 39 64 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 38 64 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((6758984141/10000000000) ≤ Real.cos (1697/2048) ∧ Real.cos (1697/2048) ≤ (3379492071/5000000000)) ∧ ((736994799/1000000000) ≤ Real.sin (1697/2048) ∧ Real.sin (1697/2048) ≤ (7369947991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((2549616531/10000000000) ≤ Real.cos (2689/2048) ∧ Real.cos (2689/2048) ≤ (637404133/2500000000)) ∧ ((9669511649/10000000000) ≤ Real.sin (2689/2048) ∧ Real.sin (2689/2048) ≤ (193390233/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-215806669/2500000000) ≤ Real.cos (1697/1024) ∧ Real.cos (1697/1024) ≤ (-34529067/400000000)) ∧ ((9962672317/10000000000) ≤ Real.sin (1697/1024) ∧ Real.sin (1697/1024) ≤ (4981336159/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-3457442157/10000000000) ≤ Real.cos (985/512) ∧ Real.cos (985/512) ≤ (-864360539/2500000000)) ∧ ((4691644001/5000000000) ≤ Real.sin (985/512) ∧ Real.sin (985/512) ≤ (9383288003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-216123921/400000000) ≤ Real.cos (2193/1024) ∧ Real.cos (2193/1024) ≤ (-675387253/1250000000)) ∧ ((525916357/625000000) ≤ Real.sin (2193/1024) ∧ Real.sin (2193/1024) ≤ (8414661713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-3427810607/5000000000) ≤ Real.cos (1191/512) ∧ Real.cos (1191/512) ≤ (-6855621213/10000000000)) ∧ ((7280141329/10000000000) ≤ Real.sin (1191/512) ∧ Real.sin (1191/512) ≤ (728014133/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-1584582591/2000000000) ≤ Real.cos (2545/1024) ∧ Real.cos (2545/1024) ≤ (-3961456477/5000000000)) ∧ ((3050715093/5000000000) ≤ Real.sin (2545/1024) ∧ Real.sin (2545/1024) ≤ (6101430187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-2175574411/2500000000) ≤ Real.cos (5379/2048) ∧ Real.cos (5379/2048) ≤ (-8702297643/10000000000)) ∧ ((4926460769/10000000000) ≤ Real.sin (5379/2048) ∧ Real.sin (5379/2048) ≤ (492646077/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-9252314127/10000000000) ≤ Real.cos (5637/2048) ∧ Real.cos (5637/2048) ≤ (-4626157063/5000000000)) ∧ ((237127037/625000000) ≤ Real.sin (5637/2048) ∧ Real.sin (5637/2048) ≤ (3794032593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((6784134863/10000000000) ≤ Real.cos (845/1024) ∧ Real.cos (845/1024) ≤ (424008429/625000000)) ∧ ((1836700747/2500000000) ≤ Real.sin (845/1024) ∧ Real.sin (845/1024) ≤ (7346802989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((1298400181/5000000000) ≤ Real.cos (2679/2048) ∧ Real.cos (2679/2048) ≤ (2596800363/10000000000)) ∧ ((965694713/1000000000) ≤ Real.sin (2679/2048) ∧ Real.sin (2679/2048) ≤ (9656947131/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-49693927/625000000) ≤ Real.cos (845/512) ∧ Real.cos (845/512) ≤ (-795102831/10000000000)) ∧ ((4984170229/5000000000) ≤ Real.sin (845/512) ∧ Real.sin (845/512) ≤ (9968340459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-3384030453/10000000000) ≤ Real.cos (981/512) ∧ Real.cos (981/512) ≤ (-846007613/2500000000)) ∧ ((58812579/62500000) ≤ Real.sin (981/512) ∧ Real.sin (981/512) ≤ (9410012641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-5333064417/10000000000) ≤ Real.cos (4369/2048) ∧ Real.cos (4369/2048) ≤ (-166658263/312500000)) ∧ ((2114805309/2500000000) ≤ Real.sin (4369/2048) ∧ Real.sin (4369/2048) ≤ (8459221237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-6787786783/10000000000) ≤ Real.cos (4745/2048) ∧ Real.cos (4745/2048) ≤ (-3393893391/5000000000)) ∧ ((293737163/400000000) ≤ Real.sin (4745/2048) ∧ Real.sin (4745/2048) ≤ (1835857269/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-1573193549/2000000000) ≤ Real.cos (5071/2048) ∧ Real.cos (5071/2048) ≤ (-61452873/78125000)) ∧ ((1543667537/2500000000) ≤ Real.sin (5071/2048) ∧ Real.sin (5071/2048) ≤ (6174670149/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-1081415697/1250000000) ≤ Real.cos (2679/1024) ∧ Real.cos (2679/1024) ≤ (-346053023/400000000)) ∧ ((2507716381/5000000000) ≤ Real.sin (2679/1024) ∧ Real.sin (2679/1024) ≤ (5015432763/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-9211024873/10000000000) ≤ Real.cos (5615/2048) ∧ Real.cos (5615/2048) ≤ (-1151378109/1250000000)) ∧ ((389320187/1000000000) ≤ Real.sin (5615/2048) ∧ Real.sin (5615/2048) ≤ (3893201871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 40 64 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((10:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1031063/4194304) :=
  rpow_hi 10 (by norm_num) (39/64) 39 64 (1031063/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((-119900891/125000000) ≤ Real.cos (5847/2048) ∧ Real.cos (5847/2048) ≤ (-9592071279/10000000000)) ∧ ((706760593/2500000000) ≤ Real.sin (5847/2048) ∧ Real.sin (5847/2048) ≤ (2827042373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 40 64 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((11:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (972885/4194304) :=
  rpow_hi 11 (by norm_num) (39/64) 39 64 (972885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (93/80) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (75/64) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (851843/1048576) := imul_nn (844925/1048576) (851843/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1657/2048) (3459/1048576) (by norm_num) hx2
  have hc2 : (3438860499/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6925501757/10000000000) := cos_encl2 _ (1657/2048) (isub (3438860499/5000000000) (6925501757/10000000000) (imul_nn (6901592601/10000000000) (3450815077/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-23871603/10000000000) (23871603/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5635729/7812500) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7259306131/10000000000) := sin_encl2 _ (1657/2048) (iadd (5635729/7812500) (7259306131/10000000000) (imul_nn (3618249969/5000000000) (7236539313/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11383409/5000000000) (11383409/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (140881613/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4588965297/10000000000) := imul_nn (140881613/312500000) (4588965297/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4728460991/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4810150237/10000000000) := imul_nn (4728460991/10000000000) (4810150237/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (453381613/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14588965297/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4728460991/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4810150237/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1339049/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1349975/1048576) := imul_nn (1339049/1048576) (1349975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1313/1024) (5463/1048576) (by norm_num) hx3
  have hc3 : (1397915269/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (361969901/1250000000) := cos_encl2 _ (1313/1024) (isub (1397915269/5000000000) (361969901/1250000000) (imul_nn (2845775561/10000000000) (569162837/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-49945023/10000000000) (49945023/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1914312433/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9601345217/10000000000) := sin_encl2 _ (1313/1024) (iadd (1914312433/2000000000) (9601345217/10000000000) (imul_nn (4793194319/5000000000) (1198314843/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-14826473/10000000000) (14826473/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1431412977/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (942653/6250000) := imul_nn (1431412977/10000000000) (942653/6250000) hp3 hc3 (by norm_num)
  have hi3 : (4900460921/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5000822913/10000000000) := imul_nn (4900460921/10000000000) (5000822913/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (15939624593/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16097210097/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1203615239/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (196219463/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (844925/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (851843/524288) := imul_nn (844925/524288) (851843/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1657/1024) (3459/524288) (by norm_num) hx4
  have hc4 : (-107880287/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-326071/8000000) := cos_encl2 _ (1657/1024) (isub (-107880287/2000000000) (-326071/8000000) (imul_py (-236750123/5000000000) (-473489939/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-65901189/10000000000) (65901189/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1997088453/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9991907513/10000000000) := sin_encl2 _ (1657/1024) (iadd (1997088453/2000000000) (9991907513/10000000000) (imul_nn (624285387/625000000) (4994391793/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-3123927/10000000000) (3123927/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-59207829/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-43780601/2500000000) := imul_px (-59207829/2500000000) (-43780601/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4290291779/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4387078801/10000000000) := imul_nn (4290291779/10000000000) (4387078801/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15702793277/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15922087693/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13919213691/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14198051951/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (980825/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (988839/524288) := imul_nn (980825/524288) (988839/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3847/2048) (4007/524288) (by norm_num) hx5
  have hc5 : (-3100767537/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-147749987/500000000) := cos_encl2 _ (3847/2048) (isub (-3100767537/10000000000) (-147749987/500000000) (imul_py (-189245491/625000000) (-3027839421/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-72839681/10000000000) (72839681/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9507144111/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2388426457/2500000000) := sin_encl2 _ (3847/2048) (iadd (9507144111/10000000000) (2388426457/2500000000) (imul_nn (1906057159/2000000000) (595660259/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5785421/2500000000) (5785421/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-119249323/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-554105427/5000000000) := imul_px (-119249323/1000000000) (-554105427/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (445681947/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1837082171/5000000000) := imul_nn (445681947/1250000000) (1837082171/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (14510300047/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14813876839/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17484669267/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17872216293/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2184077/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2201715/1048576) := imul_nn (2184077/1048576) (2201715/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4283/2048) (8819/1048576) (by norm_num) hx6
  have hc6 : (-630776549/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4900104269/10000000000) := cos_encl2 _ (4283/2048) (isub (-630776549/1250000000) (-4900104269/10000000000) (imul_py (-2486623139/5000000000) (-4973070383/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36483057/5000000000) (36483057/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4316755603/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1743494513/2000000000) := sin_encl2 _ (4283/2048) (iadd (4316755603/5000000000) (1743494513/2000000000) (imul_nn (1735067693/2000000000) (4337822653/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-41827259/10000000000) (41827259/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-870780007/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-6423611/39062500) := imul_px (-870780007/5000000000) (-6423611/39062500) hp6 hc6 (by norm_num)
  have hi6 : (2897352487/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3008593469/10000000000) := imul_nn (2897352487/10000000000) (3008593469/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12768740033/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13169432423/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10191010877/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10440404881/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2372005/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2391643/1048576) := imul_nn (2372005/1048576) (2391643/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1163/512) (9819/1048576) (by norm_num) hx7
  have hc7 : (-651901711/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6375575873/10000000000) := cos_encl2 _ (1163/512) (isub (-651901711/1000000000) (-6375575873/10000000000) (imul_py (-6447437831/10000000000) (-402947197/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-71579279/10000000000) (71579279/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7583277761/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7704362169/10000000000) := sin_encl2 _ (1163/512) (iadd (7583277761/10000000000) (7704362169/10000000000) (imul_nn (1528730479/2000000000) (1528797507/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-30187317/5000000000) (30187317/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-51326943/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-243471223/1250000000) := imul_px (-51326943/250000000) (-243471223/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (2316728651/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1213193189/5000000000) := imul_nn (2316728651/10000000000) (1213193189/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (10715662313/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11221662639/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4539750081/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1165359807/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (316847/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (319441/131072) := imul_nn (316847/131072) (319441/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4971/2048) (1297/131072) (by norm_num) hx8
  have hc8 : (-7620041503/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3745009169/5000000000) := cos_encl2 _ (4971/2048) (isub (-7620041503/10000000000) (-3745009169/5000000000) (imul_py (-1888803717/2500000000) (-7554844973/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-12965327/2000000000) (12965327/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6476156639/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6625999991/10000000000) := sin_encl2 _ (4971/2048) (iadd (6476156639/10000000000) (6625999991/10000000000) (imul_nn (818864743/1250000000) (3275619343/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-14952261/2000000000) (14952261/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2216908917/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-263676993/1250000000) := imul_px (-2216908917/10000000000) (-263676993/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (28498153/156250000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1927711083/10000000000) := imul_nn (28498153/156250000) (1927711083/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2124688349/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1822449339/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (24522632197/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (25234907223/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-185092511/500000000) (-663965109/2000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (28507559929/10000000000) (14786078451/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-2216908917/1250000000) (-263676993/156250000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7070438373/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (1875400761/2000000000) := iadd (7070438373/10000000000) (1875400761/2000000000) (iadd (24805709709/10000000000) (26252331357/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4939900411/5000000000) (667400881/625000000) hT hS8 (by norm_num)
  have f2 := imul_py (-512584053/500000000) (-9579153201/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (28498153/19531250) (1927711083/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (4037265359/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (316952041/500000000) := isub (4037265359/10000000000) (316952041/500000000) (isub (19458954023/10000000000) (5232523789/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7070438373/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4037265359/10000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (19/32) (39/64) (75/64) (2440509/8388608) (7070438373/10000000000) (4037265359/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (75/64) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (75/64) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (425763/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429277/524288) := imul_nn (425763/524288) (429277/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (835/1024) (1757/524288) (by norm_num) hx2
  have hc2 : (6831120359/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1375990771/2000000000) := cos_encl2 _ (835/1024) (isub (6831120359/10000000000) (1375990771/2000000000) (imul_nn (3427758929/5000000000) (1713889089/2500000000) pt21.1 hd2.1 (by norm_num)) (imul_px (-24397499/10000000000) (24397499/10000000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7257187103/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (292127073/400000000) := sin_encl2 _ (835/1024) (iadd (7257187103/10000000000) (292127073/400000000) (imul_nn (7280161523/10000000000) (1456040481/2000000000) pt21.2 hd2.1 (by norm_num)) (imul_px (-1148721/500000000) (1148721/500000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (279854113/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4558784417/10000000000) := imul_nn (279854113/625000000) (4558784417/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4756944227/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4839219769/10000000000) := imul_nn (4756944227/10000000000) (4839219769/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (904854113/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14558784417/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4756944227/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4839219769/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1349753/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1360775/1048576) := imul_nn (1349753/1048576) (1360775/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2647/2048) (5511/1048576) (by norm_num) hx3
  have hc3 : (1348397259/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (279790161/1000000000) := cos_encl2 _ (2647/2048) (isub (1348397259/5000000000) (279790161/1000000000) (imul_nn (2747329091/10000000000) (2747367037/10000000000) pt22.1 hd3.1 (by norm_num)) (imul_px (-50534573/10000000000) (50534573/10000000000) pt22.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9600622839/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2407408577/2500000000) := sin_encl2 _ (2647/2048) (iadd (9600622839/10000000000) (2407408577/2500000000) (imul_nn (4807531087/5000000000) (9615194973/10000000000) pt22.2 hd3.1 (by norm_num)) (imul_px (-2887867/2000000000) (2887867/2000000000) pt22.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (276141677/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (291455211/2000000000) := imul_nn (276141677/2000000000) (291455211/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (4915339443/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2507778587/5000000000) := imul_nn (4915339443/10000000000) (2507778587/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (15858374193/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2002007559/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (967228367/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9854776943/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1703053/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1703053/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (835/512) (7027/1048576) (by norm_num) hx4
  have hc4 : (-667163263/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-533362081/10000000000) := cos_encl2 _ (835/512) (isub (-667163263/10000000000) (-533362081/10000000000) (imul_py (-150067353/2500000000) (-150063983/2500000000) pt23.1 hd4.1 (by norm_num)) (imul_px (-66893851/10000000000) (66893851/10000000000) pt23.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720741/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4992995131/5000000000) := sin_encl2 _ (835/512) (iadd (9977720741/10000000000) (4992995131/5000000000) (imul_nn (9981743429/10000000000) (4990983787/5000000000) pt23.2 hd4.1 (by norm_num)) (imul_nx (-125709/312500000) (125709/312500000) pt23.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-18307927/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-114580751/5000000000) := imul_px (-18307927/625000000) (-114580751/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4286974191/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2192240377/5000000000) := imul_nn (4286974191/10000000000) (2192240377/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (15565447361/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1578689897/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13959257861/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14239257697/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1977573/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1993499/1048576) := imul_nn (1977573/1048576) (1993499/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1939/1024) (7963/1048576) (by norm_num) hx5
  have hc5 : (-648771349/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3099725679/10000000000) := cos_encl2 _ (1939/1024) (isub (-648771349/2000000000) (-3099725679/10000000000) (imul_py (-3171836943/10000000000) (-3171745481/10000000000) pt24.1 hd5.1 (by norm_num)) (imul_px (-36009901/5000000000) (36009901/5000000000) pt24.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (472964023/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (380309139/400000000) := sin_encl2 _ (1939/1024) (iadd (472964023/500000000) (380309139/400000000) (imul_nn (1896673547/2000000000) (23709103/25000000) pt24.2 hd5.1 (by norm_num)) (imul_nx (-963491/400000000) (963491/400000000) pt24.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-15594031/125000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1162487291/10000000000) := imul_px (-15594031/125000000) (-1162487291/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (709501063/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3656482371/10000000000) := imul_nn (709501063/2000000000) (3656482371/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14317924881/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14624411679/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2188345397/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4473935017/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (34395/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34395/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4317/2048) (141/16384) (by norm_num) hx6
  have hc6 : (-2595262519/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5042452691/10000000000) := cos_encl2 _ (4317/2048) (isub (-2595262519/5000000000) (-5042452691/10000000000) (imul_py (-2558291801/5000000000) (-5116394127/10000000000) pt25.1 hd6.1 (by norm_num)) (imul_px (-18485359/2500000000) (18485359/2500000000) pt25.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8547538643/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8635923011/10000000000) := sin_encl2 _ (4317/2048) (iadd (8547538643/10000000000) (8635923011/10000000000) (imul_nn (4295785871/5000000000) (1073986239/1250000000) pt25.2 hd6.1 (by norm_num)) (imul_nx (-44033099/10000000000) (44033099/10000000000) pt25.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-358273103/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-846107829/5000000000) := imul_px (-358273103/2000000000) (-846107829/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (358562579/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1490224453/5000000000) := imul_nn (358562579/1250000000) (1490224453/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (6263279683/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12932196021/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (318363497/156250000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10438094487/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1195567/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1205201/524288) := imul_nn (1195567/524288) (1205201/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4689/2048) (4817/524288) (by norm_num) hx7
  have hc7 : (-6653626573/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1303010113/2000000000) := cos_encl2 _ (4689/2048) (isub (-6653626573/10000000000) (-1303010113/2000000000) (imul_py (-263379101/400000000) (-6584199613/10000000000) pt26.1 hd7.1 (by norm_num)) (imul_px (-8643631/1250000000) (8643631/1250000000) pt26.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3732725269/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1896690147/2500000000) := sin_encl2 _ (4689/2048) (iadd (3732725269/5000000000) (1896690147/2500000000) (imul_nn (1881486683/2500000000) (3763132197/5000000000) pt26.2 hd7.1 (by norm_num)) (imul_nx (-30248097/5000000000) (30248097/5000000000) pt26.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-104773559/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1990379989/10000000000) := imul_px (-104773559/500000000) (-1990379989/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (456146371/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (95573973/400000000) := imul_nn (456146371/2000000000) (95573973/400000000) hp7 hs7 (by norm_num)
  have hS7 : (5215544093/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (341931751/312500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (22655995663/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (23265538299/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2555217/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2576047/1048576) := imul_nn (2555217/1048576) (2576047/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5011/2048) (10415/1048576) (by norm_num) hx8
  have hc8 : (-309812477/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3808874193/5000000000) := cos_encl2 _ (5011/2048) (isub (-309812477/400000000) (-3808874193/5000000000) (imul_py (-120026869/156250000) (-1536268139/2000000000) pt27.1 hd8.1 (by norm_num)) (imul_px (-63592309/10000000000) (63592309/10000000000) pt27.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6325821131/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3239367293/5000000000) := sin_encl2 _ (5011/2048) (iadd (6325821131/10000000000) (3239367293/5000000000) (imul_nn (128042399/200000000) (6402435767/10000000000) pt27.2 hd8.1 (by norm_num)) (imul_nx (-76298819/10000000000) (76298819/10000000000) pt27.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2253354009/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-134086787/625000000) := imul_px (-2253354009/10000000000) (-134086787/625000000) hp8 hc8 (by norm_num)
  have hi8 : (1781542761/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1884866961/10000000000) := imul_nn (1781542761/10000000000) (1884866961/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (8177734177/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (109955343/125000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3054692303/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1257520263/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp29 rp30 h1 h2
  have hx9 : (1349753/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1360775/524288) := imul_nn (1349753/524288) (1360775/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2647/1024) (5511/524288) (by norm_num) hx9
  have hc9 : (-4272964841/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1686878203/2000000000) := cos_encl2 _ (2647/1024) (isub (-4272964841/5000000000) (-1686878203/2000000000) (imul_py (-4245197437/5000000000) (-8489925823/10000000000) pt28.1 hd9.1 (by norm_num)) (imul_px (-6941851/1250000000) (6941851/1250000000) pt28.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1038751229/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5372539867/10000000000) := sin_encl2 _ (2647/1024) (iadd (1038751229/2000000000) (5372539867/10000000000) (imul_nn (1320750517/2500000000) (660411743/1250000000) pt28.2 hd9.1 (by norm_num)) (imul_nx (-89245923/10000000000) (89245923/10000000000) pt28.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2318344819/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-552715967/2500000000) := imul_px (-2318344819/10000000000) (-552715967/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (1361412789/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (182183221/1250000000) := imul_nn (1361412789/10000000000) (182183221/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (2929694679/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1646390893/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (25798951213/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6651967757/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-1337692601/5000000000) (-2288823967/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (944785811/312500000) (7857636913/2500000000) hT hI9 (by norm_num)
  have e3 := icmul (-20865103371/10000000000) (-4974443703/2500000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (6692657379/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (9243948873/10000000000) := iadd (6692657379/10000000000) (9243948873/10000000000) (iadd (110231043/40000000) (5828344737/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6866471903/10000000000) (777919697/1000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-5404723803/5000000000) (-10077715317/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (12252715101/10000000000) (1639648989/1250000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (956748827/2500000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (253437179/400000000) := isub (956748827/2500000000) (253437179/400000000) (isub (847209361/500000000) (580895143/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6692657379/10000000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (956748827/2500000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (19/32) (39/64) (189/160) (4551333/16777216) (6692657379/10000000000) (956748827/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (93/80) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp32 rp33 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (859011/1048576) := imul_nn (844925/1048576) (859011/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (13/16) (7043/1048576) (by norm_num) hx2
  have hc2 : (682793647/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1731404913/2500000000) := cos_encl2 _ (13/16) (isub (682793647/1000000000) (1731404913/2500000000) (imul_nn (6876700499/10000000000) (6876855623/10000000000) pt31.1 hd2.1 (by norm_num)) (imul_px (-48764029/10000000000) (48764029/10000000000) pt31.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7213732813/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1826569131/2500000000) := sin_encl2 _ (13/16) (iadd (7213732813/10000000000) (1826569131/2500000000) (imul_nn (226872587/312500000) (7260086553/10000000000) pt31.2 hd2.1 (by norm_num)) (imul_px (-46189971/10000000000) (46189971/10000000000) pt31.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4427367961/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (567451289/1250000000) := imul_nn (4427367961/10000000000) (567451289/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (4677525879/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4789123561/10000000000) := imul_nn (4677525879/10000000000) (4789123561/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14427367961/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1817451289/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4677525879/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4789123561/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp35 rp36 h1 h2
  have hx3 : (669587/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (680557/524288) := imul_nn (669587/524288) (680557/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2637/2048) (5485/524288) (by norm_num) hx3
  have hc3 : (6734199/25000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (723683517/2500000000) := cos_encl2 _ (2637/2048) (isub (6734199/25000000) (723683517/2500000000) (imul_nn (22353043/80000000) (2794283293/10000000000) pt34.1 hd3.1 (by norm_num)) (imul_px (-4018031/400000000) (4018031/400000000) pt34.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9571906823/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9630898781/10000000000) := sin_encl2 _ (2637/2048) (iadd (9571906823/10000000000) (9630898781/10000000000) (imul_nn (9601140077/10000000000) (9601665527/10000000000) pt34.2 hd3.1 (by norm_num)) (imul_px (-14616627/5000000000) (14616627/5000000000) pt34.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1355641951/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1482050599/10000000000) := imul_nn (1355641951/10000000000) (1482050599/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4817231583/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (493084303/1000000000) := imul_nn (4817231583/10000000000) (493084303/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (1972876239/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16021660911/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4747378731/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9719966591/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4 : (1689741/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1689741/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3327/2048) (13683/1048576) (by norm_num) hx4
  have hc4 : (-667198691/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-203273443/5000000000) := cos_encl2 _ (3327/2048) (isub (-667198691/10000000000) (-203273443/5000000000) (imul_py (-107379129/2000000000) (-134212483/2500000000) pt37.1 hd4.1 (by norm_num)) (imul_px (-65151523/5000000000) (65151523/5000000000) pt37.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720561/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9992582771/10000000000) := sin_encl2 _ (3327/2048) (iadd (9977720561/10000000000) (9992582771/10000000000) (imul_nn (499236329/500000000) (624098547/625000000) pt37.2 hd4.1 (by norm_num)) (imul_nx (-7006019/10000000000) (7006019/10000000000) pt37.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-11466609/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-170931851/10000000000) := imul_px (-11466609/400000000) (-170931851/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4195113301/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (429336271/1000000000) := imul_nn (4195113301/10000000000) (429336271/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (15496344687/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (792536453/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13689870763/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14013329301/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp41 rp42 h1 h2
  have hx5 : (1961855/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1993857/1048576) := imul_nn (1961855/1048576) (1993857/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3863/2048) (16001/1048576) (by norm_num) hx5
  have hc5 : (-324736077/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2956862483/10000000000) := cos_encl2 _ (3863/2048) (isub (-324736077/1000000000) (-2956862483/10000000000) (imul_py (-3102292227/10000000000) (-1550965513/5000000000) pt40.1 hd5.1 (by norm_num)) (imul_px (-145068543/10000000000) (145068543/10000000000) pt40.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2364542703/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (597122377/625000000) := sin_encl2 _ (3863/2048) (iadd (2364542703/2500000000) (597122377/625000000) (imul_nn (4752755497/5000000000) (190132357/200000000) pt40.2 hd5.1 (by norm_num)) (imul_nx (-23670091/5000000000) (23670091/5000000000) pt40.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1217855713/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1081370981/10000000000) := imul_px (-1217855713/10000000000) (-1081370981/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3459001393/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1791507503/5000000000) := imul_nn (3459001393/10000000000) (1791507503/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (7139244487/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14769358079/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4287218039/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17596344307/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp44 rp45 h1 h2
  have hx6 : (34123/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34123/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1075/512) (277/16384) (by norm_num) hx6
  have hc6 : (-5191062629/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4898393831/10000000000) := cos_encl2 _ (1075/512) (isub (-5191062629/10000000000) (-4898393831/10000000000) (imul_py (-4036071/8000000) (-504436771/1000000000) pt43.1 hd6.1 (by norm_num)) (imul_px (-145973879/10000000000) (145973879/10000000000) pt43.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4273767547/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8719361059/10000000000) := sin_encl2 _ (1075/512) (iadd (4273767547/5000000000) (8719361059/10000000000) (imul_nn (863283109/1000000000) (8634065063/10000000000) pt43.2 hd6.1 (by norm_num)) (imul_nx (-21323999/2500000000) (21323999/2500000000) pt43.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-871044887/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-319697293/2000000000) := imul_px (-871044887/5000000000) (-319697293/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (2789305971/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1463082881/5000000000) := imul_nn (2789305971/10000000000) (1463082881/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (15670499/12500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6585435807/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (19938178127/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (20522510069/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp47 rp48 h1 h2
  have hx7 : (296477/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (301283/131072) := imul_nn (296477/131072) (301283/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2335/1024) (2403/131072) (by norm_num) hx7
  have hc7 : (-3326733839/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3187090193/5000000000) := cos_encl2 _ (2335/1024) (isub (-3326733839/5000000000) (-3187090193/5000000000) (imul_py (-6514371427/10000000000) (-6513276637/10000000000) pt46.1 hd7.1 (by norm_num)) (imul_px (-139096251/10000000000) (139096251/10000000000) pt46.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7466320229/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7706456899/10000000000) := sin_encl2 _ (2335/1024) (iadd (7466320229/10000000000) (7706456899/10000000000) (imul_nn (1517150207/2000000000) (7587026093/10000000000) pt46.2 hd7.1 (by norm_num)) (imul_nx (-59715403/5000000000) (59715403/5000000000) pt46.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2032669081/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-377805121/2000000000) := imul_px (-2032669081/10000000000) (-377805121/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2212687629/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2354362781/10000000000) := imul_nn (2212687629/10000000000) (2354362781/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (10503730119/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11281846009/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5537716439/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (457537457/200000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp50 rp51 h1 h2
  have hx8 : (316847/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (322001/131072) := imul_nn (316847/131072) (322001/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4991/2048) (2577/131072) (by norm_num) hx8
  have hc8 : (-7746177377/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7490011147/10000000000) := cos_encl2 _ (4991/2048) (isub (-7746177377/10000000000) (-7490011147/10000000000) (imul_py (-7618830533/10000000000) (-7617357991/10000000000) pt49.1 hd8.1 (by norm_num)) (imul_px (-31836711/2500000000) (31836711/2500000000) pt49.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6326100753/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3313469761/5000000000) := sin_encl2 _ (4991/2048) (iadd (6326100753/10000000000) (3313469761/5000000000) (imul_nn (6475894197/10000000000) (3238573039/5000000000) pt49.2 hd8.1 (by norm_num)) (imul_nx (-37448361/2500000000) (37448361/2500000000) pt49.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1090780197/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2041977453/10000000000) := imul_px (-1090780197/5000000000) (-2041977453/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (107791521/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1866348793/10000000000) := imul_nn (107791521/625000000) (1866348793/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (332886789/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2309967139/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5968882523/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (24743221643/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp53 rp54 h1 h2
  have hx9 : (1339001/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1360775/524288) := imul_nn (1339001/524288) (1360775/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5273/2048) (10887/524288) (by norm_num) hx9
  have hc9 : (-8547286307/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8322445099/10000000000) := cos_encl2 _ (5273/2048) (isub (-8547286307/10000000000) (-8322445099/10000000000) (imul_py (-2108943769/2500000000) (-843395633/1000000000) pt52.1 hd9.1 (by norm_num)) (imul_px (-111511231/10000000000) (111511231/10000000000) pt52.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5193745161/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5545245823/10000000000) := sin_encl2 _ (5273/2048) (iadd (5193745161/10000000000) (5545245823/10000000000) (imul_nn (26844583/50000000) (335629649/625000000) pt52.2 hd9.1 (by norm_num)) (imul_nx (-175171439/10000000000) (175171439/10000000000) pt52.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2240459083/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-263486983/1250000000) := imul_px (-2240459083/10000000000) (-263486983/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (657731821/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (726774319/5000000000) := imul_nn (657731821/5000000000) (726774319/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (3040855321/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1782993173/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (12595496867/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (26196770281/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-2785926833/10000000000) (-228064149/1000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (5856906043/2000000000) (6188986979/2000000000) hT hI9 (by norm_num)
  have e3 := icmul (-20164131747/10000000000) (-2371382847/1250000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (1266894327/2000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (9693230629/10000000000) := iadd (1266894327/2000000000) (9693230629/10000000000) (iadd (13249301691/5000000000) (5732858681/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7069988621/10000000000) (8424642743/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-639569587/625000000) (-188932453/200000000) hM hI9 (by norm_num)
  have f3 := icmul (5919586389/5000000000) (6540968871/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (3434673529/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (6818583357/10000000000) := isub (3434673529/10000000000) (6818583357/10000000000) (isub (16516611271/10000000000) (3731551227/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1266894327/2000000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3434673529/10000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (39/64) (5/8) (189/160) (4397731/16777216) (1266894327/2000000000) (3434673529/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (189/160) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (381/320) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (858553/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (865863/1048576) := imul_nn (858553/1048576) (865863/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (421/512) (3655/1048576) (by norm_num) hx2
  have hc2 : (1695012249/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (26684253/39062500) := cos_encl2 _ (421/512) (isub (1695012249/2500000000) (26684253/39062500) (imul_nn (6805588209/10000000000) (1361125911/2000000000) pt55.1 hd2.1 (by norm_num)) (imul_px (-25539213/10000000000) (25539213/10000000000) pt55.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7303129337/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7350618339/10000000000) := sin_encl2 _ (421/512) (iadd (7303129337/10000000000) (7350618339/10000000000) (imul_nn (3663425791/5000000000) (3663448047/5000000000) pt55.2 hd2.1 (by norm_num)) (imul_px (-4744449/2000000000) (4744449/2000000000) pt55.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4444189529/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2263229259/5000000000) := imul_nn (4444189529/10000000000) (2263229259/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4787058463/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (152207981/312500000) := imul_nn (4787058463/10000000000) (152207981/312500000) hp2 hs2 (by norm_num)
  have hS2 : (14444189529/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7263229259/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4787058463/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (152207981/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1360457/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1371575/1048576) := imul_nn (1360457/1048576) (1371575/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (667/512) (5559/1048576) (by norm_num) hx3
  have hc3 : (519494483/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2699752413/10000000000) := cos_encl2 _ (667/512) (isub (519494483/2000000000) (2699752413/10000000000) (imul_nn (2648593803/10000000000) (105945241/400000000) pt56.1 hd3.1 (by norm_num)) (imul_px (-12780347/2500000000) (12780347/2500000000) pt56.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9628683081/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4828450949/5000000000) := sin_encl2 _ (667/512) (iadd (9628683081/10000000000) (4828450949/5000000000) (imul_nn (4821362367/5000000000) (1928572049/2000000000) pt56.2 hd3.1 (by norm_num)) (imul_px (-14041653/10000000000) (14041653/10000000000) pt56.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (53194293/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (175769429/1250000000) := imul_nn (53194293/400000000) (175769429/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2464852881/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5029759391/10000000000) := imul_nn (2464852881/5000000000) (5029759391/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (7887023427/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (318652279/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (388670569/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9900414783/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1717073/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1730735/1048576) := imul_nn (1717073/1048576) (1730735/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3367/2048) (6831/1048576) (by norm_num) hx4
  have hc4 : (-99597807/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-333412647/5000000000) := cos_encl2 _ (3367/2048) (isub (-99597807/1250000000) (-333412647/5000000000) (imul_py (-18295291/250000000) (-73179611/1000000000) pt57.1 hd4.1 (by norm_num)) (imul_px (-1015169/156250000) (1015169/156250000) pt57.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9968207587/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4988977031/5000000000) := sin_encl2 _ (3367/2048) (iadd (9968207587/10000000000) (4988977031/5000000000) (imul_nn (997297501/1000000000) (9973186639/10000000000) pt57.2 hd4.1 (by norm_num)) (imul_nx (-4767423/10000000000) (4767423/10000000000) pt57.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-43729731/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-286504593/10000000000) := imul_px (-43729731/1250000000) (-286504593/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (214144341/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (876190471/2000000000) := imul_nn (214144341/500000000) (876190471/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (7712104503/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15646109357/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2799930209/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7140683569/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1993495/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2009321/1048576) := imul_nn (1993495/1048576) (2009321/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3909/2048) (7913/1048576) (by norm_num) hx5
  have hc5 : (-3386216401/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3243727829/10000000000) := cos_encl2 _ (3909/2048) (isub (-3386216401/10000000000) (-3243727829/10000000000) (imul_py (-207188707/625000000) (-1657462459/5000000000) pt58.1 hd5.1 (by norm_num)) (imul_px (-71197089/10000000000) (71197089/10000000000) pt58.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1176157527/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9459561949/10000000000) := sin_encl2 _ (3909/2048) (iadd (1176157527/1250000000) (9459561949/10000000000) (imul_nn (9434276761/10000000000) (2358636351/2500000000) pt58.2 hd5.1 (by norm_num)) (imul_nx (-5003309/2000000000) (5003309/2000000000) pt58.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1302271159/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-608246143/5000000000) := imul_px (-1302271159/10000000000) (-608246143/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (882186567/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3637958487/10000000000) := imul_nn (882186567/2500000000) (3637958487/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14121937847/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14429617071/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17528397313/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (28670921/16000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2219327/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2237121/1048576) := imul_nn (2219327/1048576) (2237121/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (17/8) (8897/1048576) (by norm_num) hx6
  have hc6 : (-2667405813/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-40549419/78125000) := cos_encl2 _ (17/8) (isub (-2667405813/5000000000) (-40549419/78125000) (imul_py (-1315665837/2500000000) (-526247391/1000000000) pt59.1 hd6.1 (by norm_num)) (imul_px (-36074139/5000000000) (36074139/5000000000) pt59.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1691647791/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4273925379/5000000000) := sin_encl2 _ (17/8) (iadd (1691647791/2000000000) (4273925379/5000000000) (imul_nn (4251445907/5000000000) (8503197899/10000000000) pt59.2 hd6.1 (by norm_num)) (imul_nx (-44652859/10000000000) (44652859/10000000000) pt59.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-920581011/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-870920447/5000000000) := imul_px (-920581011/5000000000) (-870920447/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1419266107/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1475026607/5000000000) := imul_nn (1419266107/5000000000) (1475026607/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (491231033/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12687776177/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (20366929527/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (20869378839/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2410031/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2429393/1048576) := imul_nn (2410031/1048576) (2429393/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2363/1024) (9681/1048576) (by norm_num) hx7
  have hc7 : (-6787744971/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1662676231/2500000000) := cos_encl2 _ (2363/1024) (isub (-6787744971/10000000000) (-1662676231/2500000000) (imul_py (-6719368137/10000000000) (-3359540879/5000000000) pt60.1 hd7.1 (by norm_num)) (imul_px (-34188417/5000000000) (34188417/5000000000) pt60.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (734373243/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7468121493/10000000000) := sin_encl2 _ (2363/1024) (iadd (734373243/1000000000) (7468121493/10000000000) (imul_nn (3702884569/5000000000) (1481216957/2000000000) pt60.2 hd7.1 (by norm_num)) (imul_nx (-15509177/2500000000) (15509177/2500000000) pt60.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-427541997/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2031823063/10000000000) := imul_px (-427541997/2000000000) (-2031823063/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1121773187/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (29399819/125000000) := imul_nn (1121773187/5000000000) (29399819/125000000) hp7 hs7 (by norm_num)
  have hS7 : (126788323/125000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5327976557/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (22610475901/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (23221364359/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2596565/1048576) := imul_nn (2575659/1048576) (2596565/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5051/2048) (10453/1048576) (by norm_num) hx8
  have hc8 : (-7867610719/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-96782371/125000000) := cos_encl2 _ (5051/2048) (isub (-7867610719/10000000000) (-96782371/125000000) (imul_py (-1561058823/2000000000) (-1951226571/2500000000) pt61.1 hd8.1 (by norm_num)) (imul_px (-15579151/2500000000) (15579151/2500000000) pt61.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3086535447/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6328999677/10000000000) := sin_encl2 _ (5051/2048) (iadd (3086535447/5000000000) (6328999677/10000000000) (imul_nn (312543999/500000000) (6251190591/10000000000) pt61.2 hd8.1 (by norm_num)) (imul_nx (-38904543/5000000000) (38904543/5000000000) pt61.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2288934561/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2180547681/10000000000) := imul_px (-2288934561/10000000000) (-2180547681/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1738523669/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1841304383/10000000000) := imul_nn (1738523669/10000000000) (1841304383/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7854131279/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8475405433/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2434899957/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (12531334371/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp29 rp30 h1 h2
  have hx9 : (2721549/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2743539/1048576) := imul_nn (2721549/1048576) (2743539/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5337/2048) (10995/1048576) (by norm_num) hx9
  have hc9 : (-108162017/125000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8545453673/10000000000) := cos_encl2 _ (5337/2048) (isub (-108162017/125000000) (-8545453673/10000000000) (imul_py (-2149860973/2500000000) (-8598971141/10000000000) pt62.1 hd9.1 (by norm_num)) (imul_px (-13379367/2500000000) (13379367/2500000000) pt62.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (626678261/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (324628011/625000000) := sin_encl2 _ (5337/2048) (iadd (626678261/1250000000) (324628011/625000000) (imul_nn (127589921/250000000) (318992339/625000000) pt62.2 hd9.1 (by norm_num)) (imul_nx (-704459/78125000) (704459/78125000) pt62.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-469476087/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-447995231/2000000000) := imul_px (-469476087/2000000000) (-447995231/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (82133987/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1409044437/10000000000) := imul_nn (82133987/625000000) (1409044437/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1376687711/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3117714639/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (12831571681/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (26471713179/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10 : (2852051/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2875181/1048576) := imul_nn (2852051/1048576) (2875181/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5593/2048) (11565/1048576) (by norm_num) hx10
  have hc10 : (-1842540121/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2281021797/2500000000) := cos_encl2 _ (5593/2048) (isub (-1842540121/2000000000) (-2281021797/2500000000) (imul_py (-4584336363/5000000000) (-9168115067/10000000000) pt63.1 hd10.1 (by norm_num)) (imul_px (-44027879/10000000000) (44027879/10000000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3890555577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (255815339/625000000) := sin_encl2 _ (5593/2048) (iadd (3890555577/10000000000) (255815339/625000000) (imul_nn (3991679101/10000000000) (39919219/100000000) pt63.2 hd10.1 (by norm_num)) (imul_nx (-25280881/2500000000) (25280881/2500000000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1173835437/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2242922139/10000000000) := imul_px (-1173835437/5000000000) (-2242922139/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (956393013/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (208606009/2000000000) := imul_nn (956393013/10000000000) (208606009/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (315907997/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3992507139/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (212956291/80000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3439342903/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-810978013/5000000000) (-1234015613/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (15722163671/5000000000) (1023741911/312500000) hT hI10 (by norm_num)
  have e3 := icmul (-1173835437/500000000) (-2242922139/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (396603911/625000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (9096504149/10000000000) := iadd (396603911/625000000) (9096504149/10000000000) (iadd (7455592829/2500000000) (31525725539/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1865831607/5000000000) (4753578813/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-2235572887/2000000000) (-2599564099/2500000000) hM hI10 (by norm_num)
  have f3 := icmul (956393013/1000000000) (208606009/200000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (92490479/250000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (3183756559/5000000000) := isub (92490479/250000000) (3183756559/5000000000) (isub (1412991961/1000000000) (995715203/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (396603911/625000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (92490479/250000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (19/32) (39/64) (381/320) (4275335/16777216) (396603911/625000000) (92490479/250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (381/320) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (381/320) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (865367/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872361/1048576) := imul_nn (865367/1048576) (872361/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1697/2048) (3497/1048576) (by norm_num) hx2
  have hc2 : (6734367783/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (211986341/312500000) := cos_encl2 _ (1697/2048) (isub (6734367783/10000000000) (211986341/312500000) (imul_nn (6758946553/10000000000) (3379492071/5000000000) pt66.1 hd2.1 (by norm_num)) (imul_px (-2457877/1000000000) (2457877/1000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3673682899/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7392489197/10000000000) := sin_encl2 _ (1697/2048) (iadd (3673682899/5000000000) (7392489197/10000000000) (imul_nn (1842476751/2500000000) (7369947991/10000000000) pt66.2 hd2.1 (by norm_num)) (imul_px (-11270603/5000000000) (11270603/5000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4414246387/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4494913999/10000000000) := imul_nn (4414246387/10000000000) (4494913999/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2408027299/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (979679959/2000000000) := imul_nn (2408027299/5000000000) (979679959/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (14414246387/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14494913999/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2408027299/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (979679959/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1371161/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1382375/1048576) := imul_nn (1371161/1048576) (1382375/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2689/2048) (5607/1048576) (by norm_num) hx3
  have hc3 : (499574953/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2601321847/10000000000) := cos_encl2 _ (2689/2048) (isub (499574953/2000000000) (2601321847/10000000000) (imul_nn (31869751/125000000) (637404133/2500000000) pt67.1 hd3.1 (by norm_num)) (imul_px (-10341063/2000000000) (10341063/2000000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4827869983/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2420786273/2500000000) := sin_encl2 _ (2689/2048) (iadd (4827869983/5000000000) (2420786273/2500000000) (imul_nn (302167919/312500000) (193390233/200000000) pt67.2 hd3.1 (by norm_num)) (imul_px (-6816721/5000000000) (6816721/5000000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (127886519/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (677444129/5000000000) := imul_nn (127886519/1000000000) (677444129/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4943558381/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (630428507/1250000000) := imul_nn (4943558381/10000000000) (630428507/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (15693111577/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (15849802257/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9759612979/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9941827851/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (865367/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872361/524288) := imul_nn (865367/524288) (872361/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1697/1024) (3497/524288) (by norm_num) hx4
  have hc4 : (-929677683/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-398378233/5000000000) := cos_encl2 _ (1697/1024) (isub (-929677683/10000000000) (-398378233/5000000000) (imul_py (-215806669/2500000000) (-863207473/10000000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-66451007/10000000000) (66451007/10000000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9956692981/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9968430039/10000000000) := sin_encl2 _ (1697/1024) (iadd (9956692981/10000000000) (9968430039/10000000000) (imul_nn (4981225351/5000000000) (4981336159/5000000000) pt68.2 hd4.1 (by norm_num)) (imul_nx (-5757721/10000000000) (5757721/10000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-408187251/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-171165063/5000000000) := imul_px (-408187251/10000000000) (-171165063/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (855587903/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4376770707/10000000000) := imul_nn (855587903/2000000000) (4376770707/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (7642462163/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15507472131/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7018776247/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7159299279/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (251165/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (253155/131072) := imul_nn (251165/131072) (253155/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (985/512) (995/131072) (by norm_num) hx5
  have hc5 : (-176433651/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3386111671/10000000000) := cos_encl2 _ (985/512) (isub (-176433651/500000000) (-3386111671/10000000000) (imul_py (-3457442157/10000000000) (-1728671267/5000000000) pt69.1 hd5.1 (by norm_num)) (imul_px (-71230863/10000000000) (71230863/10000000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1169596417/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9409534303/10000000000) := sin_encl2 _ (985/512) (iadd (1169596417/1250000000) (9409534303/10000000000) (imul_nn (2345754409/2500000000) (9383288003/10000000000) pt69.2 hd5.1 (by norm_num)) (imul_nx (-262463/100000000) (262463/100000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1357057127/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-19842037/156250000) := imul_px (-1357057127/10000000000) (-19842037/156250000) hp5 hc5 (by norm_num)
  have hi5 : (877265353/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (723743771/2000000000) := imul_nn (877265353/2500000000) (723743771/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (13927867199/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14237581763/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8773306953/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17937317413/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (559177/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563639/262144) := imul_nn (559177/262144) (563639/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2193/1024) (2231/262144) (by norm_num) hx6
  have hc6 : (-2737355879/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5331288617/10000000000) := cos_encl2 _ (2193/1024) (isub (-2737355879/5000000000) (-5331288617/10000000000) (imul_py (-216123921/400000000) (-108058047/200000000) pt70.1 hd6.1 (by norm_num)) (imul_px (-71613733/10000000000) (71613733/10000000000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (523023339/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8460645263/10000000000) := sin_encl2 _ (2193/1024) (iadd (523023339/625000000) (8460645263/10000000000) (imul_nn (4207178487/5000000000) (8414661713/10000000000) pt70.2 hd6.1 (by norm_num)) (imul_nx (-919671/200000000) (919671/200000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-944722333/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-223643399/1250000000) := imul_px (-944722333/5000000000) (-223643399/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (1404186951/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (145997833/500000000) := imul_nn (1404186951/5000000000) (145997833/500000000) hp6 hs6 (by norm_num)
  have hS6 : (12038422533/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12448434571/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (636093369/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (20857274073/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (151837/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (153059/65536) := imul_nn (151837/65536) (153059/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1191/512) (611/65536) (by norm_num) hx7
  have hc7 : (-6923494847/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-212107801/312500000) := cos_encl2 _ (1191/512) (isub (-6923494847/10000000000) (-212107801/312500000) (imul_py (-3427810607/5000000000) (-1371064653/2000000000) pt71.1 hd7.1 (by norm_num)) (imul_px (-67873633/10000000000) (67873633/10000000000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (144318183/200000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7344057111/10000000000) := sin_encl2 _ (1191/512) (iadd (144318183/200000000) (7344057111/10000000000) (imul_nn (7279824931/10000000000) (728014133/1000000000) pt71.2 hd7.1 (by norm_num)) (imul_nx (-63915781/10000000000) (63915781/10000000000) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2180462603/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2073599243/10000000000) := imul_px (-2180462603/10000000000) (-2073599243/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2204495733/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2312913093/10000000000) := imul_nn (2204495733/10000000000) (2312913093/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (985795993/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (81053401/78125000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (22559483541/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (11585093583/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2595617/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2616543/1048576) := imul_nn (2595617/1048576) (2616543/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2545/1024) (10463/1048576) (by norm_num) hx8
  have hc8 : (-3991897411/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7861636659/10000000000) := cos_encl2 _ (2545/1024) (isub (-3991897411/5000000000) (-7861636659/10000000000) (imul_py (-1584582591/2000000000) (-3961259263/5000000000) pt72.1 hd8.1 (by norm_num)) (imul_px (-60881867/10000000000) (60881867/10000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6022069279/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1236097469/2000000000) := sin_encl2 _ (2545/1024) (iadd (6022069279/10000000000) (1236097469/2000000000) (imul_nn (6101126437/10000000000) (6101430187/10000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-39528579/5000000000) (39528579/5000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2322736159/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1107037457/5000000000) := imul_px (-2322736159/10000000000) (-1107037457/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (847998521/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1798097491/10000000000) := imul_nn (847998521/5000000000) (1798097491/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7535223771/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4080380207/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (24255480583/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (24968284657/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp29 rp30 h1 h2
  have hx9 : (685787/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (691237/262144) := imul_nn (685787/262144) (691237/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5379/2048) (2725/262144) (by norm_num) hx9
  have hc9 : (-8753508451/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8650616663/10000000000) := cos_encl2 _ (5379/2048) (isub (-8753508451/10000000000) (-8650616663/10000000000) (imul_py (-2175574411/2500000000) (-870182747/1000000000) pt73.1 hd9.1 (by norm_num)) (imul_px (-51210807/10000000000) (51210807/10000000000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (4835733779/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (501692159/1000000000) := sin_encl2 _ (5379/2048) (iadd (4835733779/10000000000) (501692159/1000000000) (imul_nn (4926194599/10000000000) (492646077/1000000000) pt73.2 hd9.1 (by norm_num)) (imul_nx (-4523041/500000000) (4523041/500000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2374656909/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2267541993/10000000000) := imul_px (-2374656909/10000000000) (-2267541993/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (633783107/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1360993433/10000000000) := imul_nn (633783107/5000000000) (1360993433/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2580283431/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5893218421/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (25523046797/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2632927809/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10 : (2874687/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2897601/1048576) := imul_nn (2874687/1048576) (2897601/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5637/2048) (11457/1048576) (by norm_num) hx10
  have hc10 : (-9293768663/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4605153653/5000000000) := cos_encl2 _ (5637/2048) (isub (-9293768663/10000000000) (-4605153653/5000000000) (imul_py (-9252314127/10000000000) (-4625880921/5000000000) pt74.1 hd10.1 (by norm_num)) (imul_px (-5181817/1250000000) (5181817/1250000000) pt74.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3692713053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (194756283/500000000) := sin_encl2 _ (5637/2048) (iadd (3692713053/10000000000) (194756283/500000000) (imul_nn (94845153/250000000) (3794032593/10000000000) pt74.2 hd10.1 (by norm_num)) (imul_nx (-101093067/10000000000) (101093067/10000000000) pt74.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2368329433/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1132058569/5000000000) := imul_px (-2368329433/10000000000) (-1132058569/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (907758517/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (992594187/10000000000) := imul_nn (907758517/10000000000) (992594187/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2792237429/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3629101283/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (13215402657/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (27321872277/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1474322397/10000000000) (-218143549/2000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (3933647197/1250000000) (32786246733/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-2368329433/1000000000) (-1132058569/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (6311560849/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (1131794701/1250000000) := iadd (6311560849/10000000000) (1131794701/1250000000) (iadd (29994855179/10000000000) (7923882247/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (415563461/1250000000) (217746077/500000000) hT hS10 (by norm_num)
  have f2 := imul_py (-11099510613/10000000000) (-412981333/400000000) hM hI10 (by norm_num)
  have f3 := icmul (907758517/1000000000) (992594187/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (3723099143/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (6376846983/10000000000) := isub (3723099143/10000000000) (6376846983/10000000000) (isub (13649041013/10000000000) (15454432153/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6311560849/10000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3723099143/10000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (19/32) (39/64) (6/5) (4275335/16777216) (6311560849/10000000000) (3723099143/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (189/160) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp32 rp33 h1 h2
  have hx2 : (858379/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (858379/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (845/1024) (6901/1048576) (by norm_num) hx2
  have hc2 : (3367818189/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3416243213/5000000000) := cos_encl2 _ (845/1024) (isub (3367818189/5000000000) (3416243213/5000000000) (imul_nn (339199397/500000000) (424008429/625000000) pt75.1 hd2.1 (by norm_num)) (imul_px (-24175781/5000000000) (24175781/5000000000) pt75.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (456374713/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (369572573/500000000) := sin_encl2 _ (845/1024) (iadd (456374713/625000000) (369572573/500000000) (imul_nn (7346643879/10000000000) (7346802989/10000000000) pt75.2 hd2.1 (by norm_num)) (imul_px (-44648471/10000000000) (44648471/10000000000) pt75.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4367518771/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1119640819/2500000000) := imul_nn (4367518771/10000000000) (1119640819/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4734757077/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4844954091/10000000000) := imul_nn (4734757077/10000000000) (4844954091/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14367518771/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3619640819/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4734757077/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4844954091/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp35 rp36 h1 h2
  have hx3 : (680387/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691261/524288) := imul_nn (680387/524288) (691261/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2679/2048) (5437/524288) (by norm_num) hx3
  have hc3 : (2496515729/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2696945363/10000000000) := cos_encl2 _ (2679/2048) (isub (2496515729/10000000000) (2696945363/10000000000) (imul_nn (2596660729/10000000000) (2596800363/10000000000) pt76.1 hd3.1 (by norm_num)) (imul_px (-20029/2000000) (20029/2000000) pt76.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (601843649/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2420969153/2500000000) := sin_encl2 _ (2679/2048) (iadd (601843649/625000000) (2420969153/2500000000) (imul_nn (1931285573/2000000000) (9656947131/10000000000) pt76.2 hd3.1 (by norm_num)) (imul_px (-26929481/10000000000) (26929481/10000000000) pt76.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (628207871/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (69039321/500000000) := imul_nn (628207871/5000000000) (69039321/500000000) hp3 hc3 (by norm_num)
  have hi3 : (1211553889/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (991593341/2000000000) := imul_nn (1211553889/2500000000) (991593341/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (15623934513/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (247802339/156250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9580972633/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2450730199/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4 : (858379/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/524288) := imul_nn (858379/524288) (872181/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (845/512) (6901/524288) (by norm_num) hx4
  have hc4 : (-926312239/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-331912273/5000000000) := cos_encl2 _ (845/512) (isub (-926312239/10000000000) (-331912273/5000000000) (imul_py (-49693927/625000000) (-795033953/10000000000) pt77.1 hd4.1 (by norm_num)) (imul_px (-131209407/10000000000) (131209407/10000000000) pt77.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9957011297/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (997880609/1000000000) := sin_encl2 _ (845/512) (iadd (9957011297/10000000000) (997880609/1000000000) (imul_nn (155741827/156250000) (9968340459/10000000000) pt77.2 hd4.1 (by norm_num)) (imul_nx (-10465631/10000000000) (10465631/10000000000) pt77.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-79598929/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-55820749/2000000000) := imul_px (-79598929/2000000000) (-55820749/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4186406131/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4287443491/10000000000) := imul_nn (4186406131/10000000000) (4287443491/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3806484967/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15580245951/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3441844691/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14090364287/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp41 rp42 h1 h2
  have hx5 : (996517/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1012571/524288) := imul_nn (996517/524288) (1012571/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (981/512) (8027/524288) (by norm_num) hx5
  have hc5 : (-882025113/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-809890959/2500000000) := cos_encl2 _ (981/512) (isub (-882025113/2500000000) (-809890959/2500000000) (imul_py (-3384030453/10000000000) (-676726767/2000000000) pt78.1 hd5.1 (by norm_num)) (imul_px (-144069999/10000000000) (144069999/10000000000) pt78.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9357099283/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9461823121/10000000000) := sin_encl2 _ (981/512) (iadd (9357099283/10000000000) (9461823121/10000000000) (imul_nn (9408909763/10000000000) (9410012641/10000000000) pt78.2 hd5.1 (by norm_num)) (imul_nx (-647631/125000000) (647631/125000000) pt78.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-41348167/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1184759299/10000000000) := imul_px (-41348167/312500000) (-1184759299/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (68440759/200000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3548461707/10000000000) := imul_nn (68440759/200000000) (3548461707/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3475699631/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3598871663/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8594708357/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8819412997/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp44 rp45 h1 h2
  have hx6 : (554825/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563639/262144) := imul_nn (554825/262144) (563639/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4369/2048) (4407/262144) (by norm_num) hx6
  have hc6 : (-5475275523/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-648762461/1250000000) := cos_encl2 _ (4369/2048) (isub (-5475275523/10000000000) (-648762461/1250000000) (imul_py (-5333064417/10000000000) (-2666155397/5000000000) pt79.1 hd6.1 (by norm_num)) (imul_px (-71105553/5000000000) (71105553/5000000000) pt79.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (836836973/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8548877361/10000000000) := sin_encl2 _ (4369/2048) (iadd (836836973/1000000000) (8548877361/10000000000) (imul_nn (4229012927/5000000000) (8459221237/10000000000) pt79.2 hd6.1 (by norm_num)) (imul_nx (-22414031/2500000000) (22414031/2500000000) pt79.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-459367483/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1693678457/10000000000) := imul_px (-459367483/2500000000) (-1693678457/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (2730839171/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1434476223/5000000000) := imul_nn (2730839171/10000000000) (1434476223/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (754083037/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2540361639/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3984051177/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (512694461/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp47 rp48 h1 h2
  have hx7 : (2410263/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2448617/1048576) := imul_nn (2410263/1048576) (2448617/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4745/2048) (19177/1048576) (by norm_num) hx7
  have hc7 : (-6922087911/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6652350487/10000000000) := cos_encl2 _ (4745/2048) (isub (-6922087911/10000000000) (-6652350487/10000000000) (imul_py (-6787786783/10000000000) (-1357330323/2000000000) pt80.1 hd7.1 (by norm_num)) (imul_px (-16787641/1250000000) (16787641/1250000000) pt80.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3609030891/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3733784139/5000000000) := sin_encl2 _ (4745/2048) (iadd (3609030891/5000000000) (3733784139/5000000000) (imul_nn (917775123/1250000000) (1835857269/2500000000) pt80.2 hd7.1 (by norm_num)) (imul_nx (-62069601/5000000000) (62069601/5000000000) pt80.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-528683491/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-98573147/500000000) := imul_px (-528683491/2500000000) (-98573147/500000000) hp7 hc7 (by norm_num)
  have hi7 : (534778697/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2281381061/10000000000) := imul_nn (534778697/2500000000) (2281381061/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2487648657/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2146069051/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (22059370673/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (22789159501/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp50 rp51 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2617045/1048576) := imul_nn (2575659/1048576) (2617045/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5071/2048) (20693/1048576) (by norm_num) hx8
  have hc8 : (-7987821049/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1548516551/2000000000) := cos_encl2 _ (5071/2048) (isub (-7987821049/10000000000) (-1548516551/2000000000) (imul_py (-1573193549/2000000000) (-7864436059/10000000000) pt81.1 hd8.1 (by norm_num)) (imul_px (-15231663/1250000000) (15231663/1250000000) pt81.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (300911889/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6329900167/10000000000) := sin_encl2 _ (5071/2048) (iadd (300911889/500000000) (6329900167/10000000000) (imul_nn (3086733899/5000000000) (6174670149/10000000000) pt81.2 hd8.1 (by norm_num)) (imul_nx (-77615009/5000000000) (77615009/5000000000) pt81.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2249614641/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-65963601/312500000) := imul_px (-2249614641/10000000000) (-65963601/312500000) hp8 hc8 (by norm_num)
  have hi8 : (410183163/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (445673357/2500000000) := imul_nn (410183163/2500000000) (445673357/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (7700979987/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8619510023/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (948004133/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (24571852929/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp53 rp54 h1 h2
  have hx9 : (2721549/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2765043/1048576) := imul_nn (2721549/1048576) (2765043/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2679/1024) (21747/1048576) (by norm_num) hx9
  have hc9 : (-4377671711/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1709089427/2000000000) := cos_encl2 _ (2679/1024) (isub (-4377671711/5000000000) (-1709089427/2000000000) (imul_py (-1081415697/1250000000) (-8649464981/10000000000) pt82.1 hd9.1 (by norm_num)) (imul_px (-52008923/5000000000) (52008923/5000000000) pt82.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2417464737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5194857409/10000000000) := sin_encl2 _ (2679/1024) (iadd (2417464737/5000000000) (5194857409/10000000000) (imul_nn (125358853/250000000) (5015432763/10000000000) pt82.2 hd9.1 (by norm_num)) (imul_nx (-89712323/5000000000) (89712323/5000000000) pt82.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1147498047/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-216437747/1000000000) := imul_px (-1147498047/5000000000) (-216437747/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (1224583367/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1361703007/10000000000) := imul_nn (1224583367/10000000000) (1361703007/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (5405983893/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6455132553/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6231171673/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (810423623/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp84 rp85 h1 h2
  have hx10 : (2852051/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2897709/1048576) := imul_nn (2852051/1048576) (2897709/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5615/2048) (22829/1048576) (by norm_num) hx10
  have hc10 : (-9295785449/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1824816261/2000000000) := cos_encl2 _ (5615/2048) (isub (-9295785449/10000000000) (-1824816261/2000000000) (imul_py (-9211024873/10000000000) (-9208841881/10000000000) pt83.1 hd10.1 (by norm_num)) (imul_px (-82774/9765625) (82774/9765625) pt83.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3691741997/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (511717383/1250000000) := sin_encl2 _ (5615/2048) (iadd (3691741997/10000000000) (511717383/1250000000) (imul_nn (389227919/1000000000) (3893201871/10000000000) pt83.2 hd10.1 (by norm_num)) (imul_nx (-200537193/10000000000) (200537193/10000000000) pt83.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-71410391/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2163659079/10000000000) := imul_px (-71410391/312500000) (-2163659079/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (437724677/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (251585417/2500000000) := imul_nn (437724677/5000000000) (251585417/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (3120851381/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2145736737/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (12900068023/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6734974401/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp87 rp88 h1 h2
  have hx11 : (2970077/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (3017251/1048576) := imul_nn (2970077/1048576) (3017251/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5847/2048) (23587/1048576) (by norm_num) hx11
  have hc11 : (-1931132733/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9526052127/10000000000) := cos_encl2 _ (5847/2048) (isub (-1931132733/2000000000) (-9526052127/10000000000) (imul_py (-119900891/125000000) (-299676391/312500000) pt86.1 hd11.1 (by norm_num)) (imul_px (-12718477/2000000000) (12718477/2000000000) pt86.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1305280027/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3042809457/10000000000) := sin_encl2 _ (5847/2048) (iadd (1305280027/5000000000) (3042809457/10000000000) (imul_nn (1413163569/5000000000) (2827042373/10000000000) pt86.2 hd11.1 (by norm_num)) (imul_nx (-53941771/2500000000) (53941771/2500000000) pt86.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-559917113/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2128345997/10000000000) := imul_px (-559917113/2500000000) (-2128345997/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (145815259/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (705791397/10000000000) := imul_nn (145815259/2500000000) (705791397/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (881182929/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2163127477/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (13191698541/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (27645689001/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-844971671/10000000000) (-165221799/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (31165387803/10000000000) (16587413401/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-6159088243/2500000000) (-23411805967/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (142101579/250000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (9432577237/10000000000) := iadd (142101579/250000000) (9432577237/10000000000) (iadd (7580104033/2500000000) (8211095801/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (520448667/5000000000) (2595752973/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-10799097267/10000000000) (-1978754781/2000000000) hM hI11 (by norm_num)
  have f3 := icmul (1603967849/2500000000) (7763705367/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (198185367/625000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (1744744711/2500000000) := isub (198185367/625000000) (1744744711/2500000000) (isub (10934671239/10000000000) (41858907/31250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (142101579/250000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (198185367/625000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (39/64) (5/8) (6/5) (972885/4194304) (142101579/250000000) (198185367/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (93/80) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  rcases le_total t (189/160) with g1 | g1
  · 
    rcases le_total σ (39/64) with g2 | g2
    · 
      rcases le_total t (75/64) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (39/64) with g4 | g4
    · 
      rcases le_total t (381/320) with g5 | g5
      · 
        exact bx3 σ t h1 g4 g1 g5
      · 
        exact bx4 σ t h1 g4 g5 h4
    · 
      exact bx5 σ t g4 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (19/32) ≤ s.re → s.re ≤ (5/8) → (93/80) ≤ |s.im| → |s.im| ≤ (6/5) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c91
end EM

#print axioms EM.RB_T120_c91.zeta_ne_zero_rect
