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

namespace RB_T120_c94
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

theorem pt0 : ((3438427811/5000000000) ≤ Real.cos (13/16) ∧ Real.cos (13/16) ≤ (6876855623/10000000000)) ∧ ((907510819/1250000000) ≤ Real.sin (13/16) ∧ Real.sin (13/16) ≤ (7260086553/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (41/64) 41 64 (10761491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 40 64 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((698570823/2500000000) ≤ Real.cos (2637/2048) ∧ Real.cos (2637/2048) ≤ (2794283293/10000000000)) ∧ ((4800832763/5000000000) ≤ Real.sin (2637/2048) ∧ Real.sin (2637/2048) ≤ (9601665527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (41/64) 41 64 (4149865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 40 64 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-107379129/2000000000) ≤ Real.cos (3327/2048) ∧ Real.cos (3327/2048) ≤ (-134223911/2500000000)) ∧ ((9985576751/10000000000) ≤ Real.sin (3327/2048) ∧ Real.sin (3327/2048) ≤ (624098547/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (41/64) 41 64 (1725699/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 40 64 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-3102292227/10000000000) ≤ Real.cos (3863/2048) ∧ Real.cos (3863/2048) ≤ (-1551146113/5000000000)) ∧ ((9506617849/10000000000) ≤ Real.sin (3863/2048) ∧ Real.sin (3863/2048) ≤ (190132357/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (41/64) 41 64 (2991659/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 40 64 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-4036071/8000000) ≤ Real.cos (1075/512) ∧ Real.cos (1075/512) ≤ (-5045088749/10000000000)) ∧ ((4317032531/5000000000) ≤ Real.sin (1075/512) ∧ Real.sin (1075/512) ≤ (8634065063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (41/64) 41 64 (665467/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 40 64 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp15 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 42 64 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp16 : (((2:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1345187/2097152) :=
  rpow_hi 2 (by norm_num) (41/64) 41 64 (1345187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 42 64 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp18 : (((3:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (8299735/16777216) :=
  rpow_hi 3 (by norm_num) (41/64) 41 64 (8299735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp19 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 42 64 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((4:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (6902801/16777216) :=
  rpow_hi 4 (by norm_num) (41/64) 41 64 (6902801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 42 64 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((5:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5983323/16777216) :=
  rpow_hi 5 (by norm_num) (41/64) 41 64 (5983323/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt23 : ((6784134863/10000000000) ≤ Real.cos (845/1024) ∧ Real.cos (845/1024) ≤ (424008429/625000000)) ∧ ((1836700747/2500000000) ≤ Real.sin (845/1024) ∧ Real.sin (845/1024) ≤ (7346802989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((1298400181/5000000000) ≤ Real.cos (2679/2048) ∧ Real.cos (2679/2048) ≤ (2596800363/10000000000)) ∧ ((965694713/1000000000) ≤ Real.sin (2679/2048) ∧ Real.sin (2679/2048) ≤ (9656947131/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt25 : ((-49693927/625000000) ≤ Real.cos (845/512) ∧ Real.cos (845/512) ≤ (-795102831/10000000000)) ∧ ((4984170229/5000000000) ≤ Real.sin (845/512) ∧ Real.sin (845/512) ≤ (9968340459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((-3384030453/10000000000) ≤ Real.cos (981/512) ∧ Real.cos (981/512) ≤ (-846007613/2500000000)) ∧ ((58812579/62500000) ≤ Real.sin (981/512) ∧ Real.sin (981/512) ≤ (9410012641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((-5333064417/10000000000) ≤ Real.cos (4369/2048) ∧ Real.cos (4369/2048) ≤ (-166658263/312500000)) ∧ ((2114805309/2500000000) ≤ Real.sin (4369/2048) ∧ Real.sin (4369/2048) ≤ (8459221237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((-6787786783/10000000000) ≤ Real.cos (4745/2048) ∧ Real.cos (4745/2048) ≤ (-3393893391/5000000000)) ∧ ((293737163/400000000) ≤ Real.sin (4745/2048) ∧ Real.sin (4745/2048) ≤ (1835857269/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp29 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (41/64) 41 64 (4823127/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 40 64 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 22 32 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((2:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5322787/8388608) :=
  rpow_hi 2 (by norm_num) (21/32) 21 32 (5322787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 22 32 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((3:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (8158479/16777216) :=
  rpow_hi 3 (by norm_num) (21/32) 21 32 (8158479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 22 32 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((4:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (6754889/16777216) :=
  rpow_hi 4 (by norm_num) (21/32) 21 32 (6754889/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 22 32 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((5:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5834733/16777216) :=
  rpow_hi 5 (by norm_num) (21/32) 21 32 (5834733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (93/80) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (859011/1048576) := imul_nn (844925/1048576) (859011/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (13/16) (7043/1048576) (by norm_num) hx2
  have hc2 : (682793647/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1731404913/2500000000) := cos_encl2 _ (13/16) (isub (682793647/1000000000) (1731404913/2500000000) (imul_nn (6876700499/10000000000) (6876855623/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-48764029/10000000000) (48764029/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7213732813/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1826569131/2500000000) := sin_encl2 _ (13/16) (iadd (7213732813/10000000000) (1826569131/2500000000) (imul_nn (226872587/312500000) (7260086553/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-46189971/10000000000) (46189971/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4379676393/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2245354859/5000000000) := imul_nn (4379676393/10000000000) (2245354859/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1156784903/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (947507043/2000000000) := imul_nn (1156784903/2500000000) (947507043/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (14379676393/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7245354859/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1156784903/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (947507043/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (669587/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (680557/524288) := imul_nn (669587/524288) (680557/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2637/2048) (5485/524288) (by norm_num) hx3
  have hc3 : (6734199/25000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (723683517/2500000000) := cos_encl2 _ (2637/2048) (isub (6734199/25000000) (723683517/2500000000) (imul_nn (22353043/80000000) (2794283293/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4018031/400000000) (4018031/400000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9571906823/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9630898781/10000000000) := sin_encl2 _ (2637/2048) (iadd (9571906823/10000000000) (9630898781/10000000000) (imul_nn (9601140077/10000000000) (9601665527/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-14616627/5000000000) (14616627/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4164281/31250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (291365407/2000000000) := imul_nn (4164281/31250000) (291365407/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1183811459/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2423461601/5000000000) := imul_nn (1183811459/2500000000) (2423461601/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (15712246313/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (15947536753/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1170298181/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9584458417/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1689741/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1689741/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3327/2048) (13683/1048576) (by norm_num) hx4
  have hc4 : (-667198691/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-203273443/5000000000) := cos_encl2 _ (3327/2048) (isub (-667198691/10000000000) (-203273443/5000000000) (imul_py (-107379129/2000000000) (-134212483/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-65151523/5000000000) (65151523/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720561/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9992582771/10000000000) := sin_encl2 _ (3327/2048) (iadd (9977720561/10000000000) (9992582771/10000000000) (imul_nn (499236329/500000000) (624098547/625000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-7006019/10000000000) (7006019/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-140261299/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-167269123/10000000000) := imul_px (-140261299/5000000000) (-167269123/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4105220411/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4201365067/10000000000) := imul_nn (4105220411/10000000000) (4201365067/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3086344743/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1578026763/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13467605859/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3446455871/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1961855/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1993857/1048576) := imul_nn (1961855/1048576) (1993857/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3863/2048) (16001/1048576) (by norm_num) hx5
  have hc5 : (-324736077/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2956862483/10000000000) := cos_encl2 _ (3863/2048) (isub (-324736077/1000000000) (-2956862483/10000000000) (imul_py (-3102292227/10000000000) (-1550965513/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-145068543/10000000000) (145068543/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2364542703/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (597122377/625000000) := sin_encl2 _ (3863/2048) (iadd (2364542703/2500000000) (597122377/625000000) (imul_nn (4752755497/5000000000) (190132357/200000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-23670091/5000000000) (23670091/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1187611729/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-527258173/5000000000) := imul_px (-1187611729/10000000000) (-527258173/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (210818811/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (349403513/1000000000) := imul_nn (210818811/625000000) (349403513/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (7122055993/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3681437821/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3368141367/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8639929307/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (34123/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34123/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1075/512) (277/16384) (by norm_num) hx6
  have hc6 : (-5191062629/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4898393831/10000000000) := cos_encl2 _ (1075/512) (isub (-5191062629/10000000000) (-4898393831/10000000000) (imul_py (-4036071/8000000) (-504436771/1000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-145973879/10000000000) (145973879/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4273767547/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8719361059/10000000000) := sin_encl2 _ (1075/512) (iadd (4273767547/5000000000) (8719361059/10000000000) (imul_nn (863283109/1000000000) (8634065063/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-21323999/2500000000) (21323999/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1323433/7812500) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1554355357/10000000000) := imul_px (-1323433/7812500) (-1554355357/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (2712298649/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2845380313/10000000000) := imul_nn (2712298649/10000000000) (2845380313/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6275058873/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13171395927/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4888251371/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (20125238927/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-4939273473/10000000000) (-1127549641/2500000000) hM hS6 (by norm_num)
  have e2 := imul_nn (181842951/80000000) (23772938483/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-3970299/3906250) (-4663066071/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3813564981/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9936607777/10000000000) := iadd (3813564981/5000000000) (9936607777/10000000000) (iadd (8895547701/5000000000) (19262739919/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14589511879/10000000000) (15558711439/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-3773482299/5000000000) (-1405372269/2000000000) hM hI6 (by norm_num)
  have f3 := icmul (8136895947/5000000000) (8536140939/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (2272045673/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6831884143/10000000000) := isub (2272045673/5000000000) (6831884143/10000000000) (isub (2702046653/1250000000) (23105676037/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3813564981/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2272045673/5000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (5/8) (41/64) (189/160) (1368723/4194304) (3813564981/5000000000) (2272045673/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (93/80) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp15 rp16 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (859011/1048576) := imul_nn (844925/1048576) (859011/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (13/16) (7043/1048576) (by norm_num) hx2
  have hc2 : (682793647/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1731404913/2500000000) := cos_encl2 _ (13/16) (isub (682793647/1000000000) (1731404913/2500000000) (imul_nn (6876700499/10000000000) (6876855623/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-48764029/10000000000) (48764029/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7213732813/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1826569131/2500000000) := sin_encl2 _ (13/16) (iadd (7213732813/10000000000) (1826569131/2500000000) (imul_nn (226872587/312500000) (7260086553/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-46189971/10000000000) (46189971/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4332498837/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (888467171/2000000000) := imul_nn (4332498837/10000000000) (888467171/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (11443241/25000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (585812819/1250000000) := imul_nn (11443241/25000000) (585812819/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (14332498837/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2888467171/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (11443241/25000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (585812819/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp17 rp18 h1 h2
  have hx3 : (669587/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (680557/524288) := imul_nn (669587/524288) (680557/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2637/2048) (5485/524288) (by norm_num) hx3
  have hc3 : (6734199/25000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (723683517/2500000000) := cos_encl2 _ (2637/2048) (isub (6734199/25000000) (723683517/2500000000) (imul_nn (22353043/80000000) (2794283293/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4018031/400000000) (4018031/400000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9571906823/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9630898781/10000000000) := sin_encl2 _ (2637/2048) (iadd (9571906823/10000000000) (9630898781/10000000000) (imul_nn (9601140077/10000000000) (9601665527/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-14616627/5000000000) (14616627/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1309890447/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1432032923/10000000000) := imul_nn (1309890447/10000000000) (1432032923/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1163663759/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2382216087/5000000000) := imul_nn (1163663759/2500000000) (2382216087/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3910597321/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7937184389/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2307987859/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4725467363/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4 : (1689741/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1689741/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3327/2048) (13683/1048576) (by norm_num) hx4
  have hc4 : (-667198691/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-203273443/5000000000) := cos_encl2 _ (3327/2048) (isub (-667198691/10000000000) (-203273443/5000000000) (imul_py (-107379129/2000000000) (-134212483/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-65151523/5000000000) (65151523/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720561/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9992582771/10000000000) := sin_encl2 _ (3327/2048) (iadd (9977720561/10000000000) (9992582771/10000000000) (imul_nn (499236329/500000000) (624098547/625000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-7006019/10000000000) (7006019/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-68627891/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-163684907/10000000000) := imul_px (-68627891/2500000000) (-163684907/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (401725441/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4111338279/10000000000) := imul_nn (401725441/1000000000) (4111338279/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (384196943/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15710683871/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6624602923/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2712454601/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp21 rp22 h1 h2
  have hx5 : (1961855/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1993857/1048576) := imul_nn (1961855/1048576) (1993857/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3863/2048) (16001/1048576) (by norm_num) hx5
  have hc5 : (-324736077/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2956862483/10000000000) := cos_encl2 _ (3863/2048) (isub (-324736077/1000000000) (-2956862483/10000000000) (imul_py (-3102292227/10000000000) (-1550965513/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-145068543/10000000000) (145068543/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2364542703/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (597122377/625000000) := sin_encl2 _ (3863/2048) (iadd (2364542703/2500000000) (597122377/625000000) (imul_nn (4752755497/5000000000) (190132357/200000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-23670091/5000000000) (23670091/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-289529687/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1028328437/10000000000) := imul_px (-289529687/2500000000) (-1028328437/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (822333307/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (85181619/250000000) := imul_nn (822333307/2500000000) (85181619/250000000) hp5 hs5 (by norm_num)
  have hS5 : (3552439743/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7341177717/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8269269537/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3393907553/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-1055294297/2000000000) (-2442302323/5000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (19226051673/10000000000) (4009053297/2000000000) hT hI5 (by norm_num)
  have e3 := icmul (-289529687/500000000) (-1028328437/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (509936653/625000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (5009509827/5000000000) := iadd (509936653/625000000) (5009509827/5000000000) (iadd (3487395047/2500000000) (15160661839/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4129711201/2500000000) (17343532357/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-1219685527/2000000000) (-2842561403/5000000000) hM hI5 (by norm_num)
  have f3 := icmul (822333307/500000000) (85181619/50000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (516764381/1000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (1748823463/2500000000) := isub (516764381/1000000000) (1748823463/2500000000) (isub (2220396761/1000000000) (2930244999/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (509936653/625000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (516764381/1000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (41/64) (21/32) (189/160) (5983323/16777216) (509936653/625000000) (516764381/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (189/160) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (858379/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (858379/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (845/1024) (6901/1048576) (by norm_num) hx2
  have hc2 : (3367818189/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3416243213/5000000000) := cos_encl2 _ (845/1024) (isub (3367818189/5000000000) (3416243213/5000000000) (imul_nn (339199397/500000000) (424008429/625000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-24175781/5000000000) (24175781/5000000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (456374713/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (369572573/500000000) := sin_encl2 _ (845/1024) (iadd (456374713/625000000) (369572573/500000000) (imul_nn (7346643879/10000000000) (7346802989/10000000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-44648471/10000000000) (44648471/10000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2160235949/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4430320279/10000000000) := imul_nn (2160235949/5000000000) (4430320279/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1170938579/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (239638217/500000000) := imul_nn (1170938579/2500000000) (239638217/500000000) hp2 hs2 (by norm_num)
  have hS2 : (7160235949/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14430320279/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1170938579/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (239638217/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (680387/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691261/524288) := imul_nn (680387/524288) (691261/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2679/2048) (5437/524288) (by norm_num) hx3
  have hc3 : (2496515729/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2696945363/10000000000) := cos_encl2 _ (2679/2048) (isub (2496515729/10000000000) (2696945363/10000000000) (imul_nn (2596660729/10000000000) (2596800363/10000000000) pt24.1 hd3.1 (by norm_num)) (imul_px (-20029/2000000) (20029/2000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (601843649/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2420969153/2500000000) := sin_encl2 _ (2679/2048) (iadd (601843649/625000000) (2420969153/2500000000) (imul_nn (1931285573/2000000000) (9656947131/10000000000) pt24.2 hd3.1 (by norm_num)) (imul_px (-26929481/10000000000) (26929481/10000000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (308758117/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1357286309/10000000000) := imul_nn (308758117/2500000000) (1357286309/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4763736523/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4873585249/10000000000) := imul_nn (4763736523/10000000000) (4873585249/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (7777752183/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3946901647/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9447490839/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9666349589/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (858379/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/524288) := imul_nn (858379/524288) (872181/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (845/512) (6901/524288) (by norm_num) hx4
  have hc4 : (-926312239/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-331912273/5000000000) := cos_encl2 _ (845/512) (isub (-926312239/10000000000) (-331912273/5000000000) (imul_py (-49693927/625000000) (-795033953/10000000000) pt25.1 hd4.1 (by norm_num)) (imul_px (-131209407/10000000000) (131209407/10000000000) pt25.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9957011297/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (997880609/1000000000) := sin_encl2 _ (845/512) (iadd (9957011297/10000000000) (997880609/1000000000) (imul_nn (155741827/156250000) (9968340459/10000000000) pt25.2 hd4.1 (by norm_num)) (imul_nx (-10465631/10000000000) (10465631/10000000000) pt25.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-77893293/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-27312311/1000000000) := imul_px (-77893293/2000000000) (-27312311/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4096699819/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1048893171/2500000000) := imul_nn (4096699819/10000000000) (1048893171/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (15166037901/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7757241739/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6772095329/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13861922273/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (996517/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1012571/524288) := imul_nn (996517/524288) (1012571/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (981/512) (8027/524288) (by norm_num) hx5
  have hc5 : (-882025113/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-809890959/2500000000) := cos_encl2 _ (981/512) (isub (-882025113/2500000000) (-809890959/2500000000) (imul_py (-3384030453/10000000000) (-676726767/2000000000) pt26.1 hd5.1 (by norm_num)) (imul_px (-144069999/10000000000) (144069999/10000000000) pt26.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9357099283/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9461823121/10000000000) := sin_encl2 _ (981/512) (iadd (9357099283/10000000000) (9461823121/10000000000) (imul_nn (9408909763/10000000000) (9410012641/10000000000) pt26.2 hd5.1 (by norm_num)) (imul_nx (-647631/125000000) (647631/125000000) pt26.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1290282717/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1155337131/10000000000) := imul_px (-1290282717/10000000000) (-1155337131/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1668527739/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3460339921/10000000000) := imul_nn (1668527739/5000000000) (3460339921/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (867234699/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14359146347/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2110155767/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8661131097/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (554825/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563639/262144) := imul_nn (554825/262144) (563639/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4369/2048) (4407/262144) (by norm_num) hx6
  have hc6 : (-5475275523/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-648762461/1250000000) := cos_encl2 _ (4369/2048) (isub (-5475275523/10000000000) (-648762461/1250000000) (imul_py (-5333064417/10000000000) (-2666155397/5000000000) pt27.1 hd6.1 (by norm_num)) (imul_px (-71105553/5000000000) (71105553/5000000000) pt27.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (836836973/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8548877361/10000000000) := sin_encl2 _ (4369/2048) (iadd (836836973/1000000000) (8548877361/10000000000) (imul_nn (4229012927/5000000000) (8459221237/10000000000) pt27.2 hd6.1 (by norm_num)) (imul_nx (-22414031/2500000000) (22414031/2500000000) pt27.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1786741147/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1646919283/10000000000) := imul_px (-1786741147/10000000000) (-1646919283/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (663861501/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (139487327/500000000) := imul_nn (663861501/2500000000) (139487327/500000000) hp6 hs6 (by norm_num)
  have hS6 : (12089014037/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1589028383/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (976834607/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10056004367/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp29 rp30 h1 h2
  have hx7 : (2410263/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2448617/1048576) := imul_nn (2410263/1048576) (2448617/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4745/2048) (19177/1048576) (by norm_num) hx7
  have hc7 : (-6922087911/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6652350487/10000000000) := cos_encl2 _ (4745/2048) (isub (-6922087911/10000000000) (-6652350487/10000000000) (imul_py (-6787786783/10000000000) (-1357330323/2000000000) pt28.1 hd7.1 (by norm_num)) (imul_px (-16787641/1250000000) (16787641/1250000000) pt28.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3609030891/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3733784139/5000000000) := sin_encl2 _ (4745/2048) (iadd (3609030891/5000000000) (3733784139/5000000000) (imul_nn (917775123/1250000000) (1835857269/2500000000) pt28.2 hd7.1 (by norm_num)) (imul_nx (-62069601/5000000000) (62069601/5000000000) pt28.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-410280653/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-38248457/200000000) := imul_px (-410280653/2000000000) (-38248457/200000000) hp7 hc7 (by norm_num)
  have hi7 : (207505397/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1106529861/5000000000) := imul_nn (207505397/1000000000) (1106529861/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2509402693/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5399902107/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2161174611/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2790633557/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-4049926581/10000000000) (-3607266371/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (6382218773/2500000000) (6697520537/2500000000) hT hI7 (by norm_num)
  have e3 := icmul (-2871964571/2000000000) (-267739199/200000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (889890707/1250000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (9795855827/10000000000) := iadd (889890707/1250000000) (9795855827/10000000000) (iadd (21478948511/10000000000) (23182815777/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2964231931/2500000000) (12959765057/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-8371900671/10000000000) (-3883360629/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (1452537779/1000000000) (7745709027/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (258264433/625000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (3403143969/5000000000) := isub (258264433/625000000) (3403143969/5000000000) (isub (9811824491/5000000000) (333307277/156250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (889890707/1250000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (258264433/625000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (5/8) (41/64) (6/5) (4972031/16777216) (889890707/1250000000) (258264433/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (189/160) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp15 rp16 h1 h2
  have hx2 : (858379/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (858379/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (845/1024) (6901/1048576) (by norm_num) hx2
  have hc2 : (3367818189/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3416243213/5000000000) := cos_encl2 _ (845/1024) (isub (3367818189/5000000000) (3416243213/5000000000) (imul_nn (339199397/500000000) (424008429/625000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-24175781/5000000000) (24175781/5000000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (456374713/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (369572573/500000000) := sin_encl2 _ (845/1024) (iadd (456374713/625000000) (369572573/500000000) (imul_nn (7346643879/10000000000) (7346802989/10000000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-44648471/10000000000) (44648471/10000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (534241511/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4382596931/10000000000) := imul_nn (534241511/1250000000) (4382596931/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (926660251/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4741136749/10000000000) := imul_nn (926660251/2000000000) (4741136749/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1784241511/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14382596931/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (926660251/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4741136749/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp17 rp18 h1 h2
  have hx3 : (680387/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691261/524288) := imul_nn (680387/524288) (691261/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2679/2048) (5437/524288) (by norm_num) hx3
  have hc3 : (2496515729/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2696945363/10000000000) := cos_encl2 _ (2679/2048) (isub (2496515729/10000000000) (2696945363/10000000000) (imul_nn (2596660729/10000000000) (2596800363/10000000000) pt24.1 hd3.1 (by norm_num)) (imul_px (-20029/2000000) (20029/2000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (601843649/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2420969153/2500000000) := sin_encl2 _ (2679/2048) (iadd (601843649/625000000) (2420969153/2500000000) (imul_nn (1931285573/2000000000) (9656947131/10000000000) pt24.2 hd3.1 (by norm_num)) (imul_px (-26929481/10000000000) (26929481/10000000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (60700651/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (266837261/2000000000) := imul_nn (60700651/500000000) (266837261/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (4682660829/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4790640453/10000000000) := imul_nn (4682660829/10000000000) (4790640453/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3871986277/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3929195809/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2328990521/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4765888601/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4 : (858379/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/524288) := imul_nn (858379/524288) (872181/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (845/512) (6901/524288) (by norm_num) hx4
  have hc4 : (-926312239/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-331912273/5000000000) := cos_encl2 _ (845/512) (isub (-926312239/10000000000) (-331912273/5000000000) (imul_py (-49693927/625000000) (-795033953/10000000000) pt25.1 hd4.1 (by norm_num)) (imul_px (-131209407/10000000000) (131209407/10000000000) pt25.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9957011297/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (997880609/1000000000) := sin_encl2 _ (845/512) (iadd (9957011297/10000000000) (997880609/1000000000) (imul_nn (155741827/156250000) (9968340459/10000000000) pt25.2 hd4.1 (by norm_num)) (imul_nx (-10465631/10000000000) (10465631/10000000000) pt25.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-381120983/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-16704417/625000000) := imul_px (-381120983/10000000000) (-16704417/625000000) hp4 hc4 (by norm_num)
  have hi4 : (801783279/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (821134003/2000000000) := imul_nn (801783279/2000000000) (821134003/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (120854593/80000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3862378141/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13324878479/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13637447217/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp21 rp22 h1 h2
  have hx5 : (996517/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1012571/524288) := imul_nn (996517/524288) (1012571/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (981/512) (8027/524288) (by norm_num) hx5
  have hc5 : (-882025113/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-809890959/2500000000) := cos_encl2 _ (981/512) (isub (-882025113/2500000000) (-809890959/2500000000) (imul_py (-3384030453/10000000000) (-676726767/2000000000) pt26.1 hd5.1 (by norm_num)) (imul_px (-144069999/10000000000) (144069999/10000000000) pt26.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9357099283/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9461823121/10000000000) := sin_encl2 _ (981/512) (iadd (9357099283/10000000000) (9461823121/10000000000) (imul_nn (9408909763/10000000000) (9410012641/10000000000) pt26.2 hd5.1 (by norm_num)) (imul_nx (-647631/125000000) (647631/125000000) pt26.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-62912001/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-225329087/2000000000) := imul_px (-62912001/500000000) (-225329087/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (1627091443/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (843601583/2500000000) := imul_nn (1627091443/5000000000) (843601583/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (2769716821/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14322867129/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3315812273/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17011853549/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-41178243/80000000) (-2380225393/5000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (19584016237/10000000000) (20414224259/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (-62912001/100000000) (-225329087/400000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (4072767881/5000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (5010273149/5000000000) := iadd (4072767881/5000000000) (5010273149/5000000000) (iadd (7218367931/5000000000) (15653773473/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8179319987/5000000000) (3437488111/2000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-611363487/1000000000) (-712381543/1250000000) hM hI5 (by norm_num)
  have f3 := icmul (1627091443/1000000000) (843601583/500000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (2592830329/5000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (1406032199/2000000000) := isub (2592830329/5000000000) (1406032199/2000000000) (isub (11028846159/5000000000) (932043017/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4072767881/5000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2592830329/5000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (41/64) (21/32) (6/5) (5983323/16777216) (4072767881/5000000000) (2592830329/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (93/80) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (859011/1048576) := imul_nn (844925/1048576) (859011/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (13/16) (7043/1048576) (by norm_num) hx2
  have hc2 : (682793647/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1731404913/2500000000) := cos_encl2 _ (13/16) (isub (682793647/1000000000) (1731404913/2500000000) (imul_nn (6876700499/10000000000) (6876855623/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-48764029/10000000000) (48764029/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7213732813/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1826569131/2500000000) := sin_encl2 _ (13/16) (iadd (7213732813/10000000000) (1826569131/2500000000) (imul_nn (226872587/312500000) (7260086553/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-46189971/10000000000) (46189971/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (847932431/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2197241679/5000000000) := imul_nn (847932431/2000000000) (2197241679/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4479214201/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (463601991/1000000000) := imul_nn (4479214201/10000000000) (463601991/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (2847932431/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7197241679/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4479214201/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (463601991/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp33 rp34 h1 h2
  have hx3 : (669587/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (680557/524288) := imul_nn (669587/524288) (680557/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2637/2048) (5485/524288) (by norm_num) hx3
  have hc3 : (6734199/25000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (723683517/2500000000) := cos_encl2 _ (2637/2048) (isub (6734199/25000000) (723683517/2500000000) (imul_nn (22353043/80000000) (2794283293/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4018031/400000000) (4018031/400000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9571906823/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9630898781/10000000000) := sin_encl2 _ (2637/2048) (iadd (9571906823/10000000000) (9630898781/10000000000) (imul_nn (9601140077/10000000000) (9601665527/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-14616627/5000000000) (14616627/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1265683009/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (140766067/1000000000) := imul_nn (1265683009/10000000000) (140766067/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (1124391319/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (468334469/1000000000) := imul_nn (1124391319/2500000000) (468334469/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (3876336291/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3950536007/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8976779477/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (46596823/50000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp35 rp36 h1 h2
  have hx4 : (1689741/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1689741/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3327/2048) (13683/1048576) (by norm_num) hx4
  have hc4 : (-667198691/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-203273443/5000000000) := cos_encl2 _ (3327/2048) (isub (-667198691/10000000000) (-203273443/5000000000) (imul_py (-107379129/2000000000) (-134212483/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-65151523/5000000000) (65151523/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720561/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9992582771/10000000000) := sin_encl2 _ (3327/2048) (iadd (9977720561/10000000000) (9992582771/10000000000) (imul_nn (499236329/500000000) (624098547/625000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-7006019/10000000000) (7006019/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-134314689/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-78372601/5000000000) := imul_px (-134314689/5000000000) (-78372601/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (769387191/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4023241249/10000000000) := imul_nn (769387191/2000000000) (4023241249/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (7618357893/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7822699413/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1602964429/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13342605849/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5 : (1961855/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1993857/1048576) := imul_nn (1961855/1048576) (1993857/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3863/2048) (16001/1048576) (by norm_num) hx5
  have hc5 : (-324736077/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2956862483/10000000000) := cos_encl2 _ (3863/2048) (isub (-324736077/1000000000) (-2956862483/10000000000) (imul_py (-3102292227/10000000000) (-1550965513/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-145068543/10000000000) (145068543/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2364542703/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (597122377/625000000) := sin_encl2 _ (3863/2048) (iadd (2364542703/2500000000) (597122377/625000000) (imul_nn (4752755497/5000000000) (190132357/200000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-23670091/5000000000) (23670091/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1129357997/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-488943971/5000000000) := imul_px (-1129357997/10000000000) (-488943971/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (3127988281/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3322648657/10000000000) := imul_nn (3127988281/10000000000) (3322648657/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14107357789/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3666877721/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (15951703713/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8332627253/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-5041956867/10000000000) (-4408549309/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (9271927783/5000000000) (9842915943/5000000000) hT hI5 (by norm_num)
  have e3 := icmul (-1129357997/2000000000) (-488943971/1000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (3927554357/5000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (10387842867/10000000000) := iadd (3927554357/5000000000) (10387842867/10000000000) (iadd (13501898699/10000000000) (15277282577/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16399803429/10000000000) (1082874827/625000000) hT hS5 (by norm_num)
  have f2 := imul_py (-5728681237/10000000000) (-498490741/1000000000) hM hI5 (by norm_num)
  have f3 := icmul (3127988281/2000000000) (3322648657/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (2385733777/5000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (926842133/1250000000) := isub (2385733777/5000000000) (926842133/1250000000) (isub (21384710839/10000000000) (23054678469/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3927554357/5000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2385733777/5000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (21/32) (11/16) (189/160) (5834733/16777216) (3927554357/5000000000) (2385733777/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (189/160) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2 : (858379/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (858379/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (845/1024) (6901/1048576) (by norm_num) hx2
  have hc2 : (3367818189/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3416243213/5000000000) := cos_encl2 _ (845/1024) (isub (3367818189/5000000000) (3416243213/5000000000) (imul_nn (339199397/500000000) (424008429/625000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-24175781/5000000000) (24175781/5000000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (456374713/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (369572573/500000000) := sin_encl2 _ (845/1024) (iadd (456374713/625000000) (369572573/500000000) (imul_nn (7346643879/10000000000) (7346802989/10000000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-44648471/10000000000) (44648471/10000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4182350373/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4335387937/10000000000) := imul_nn (4182350373/10000000000) (4335387937/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (906803797/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (586258199/1250000000) := imul_nn (906803797/2000000000) (586258199/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (14182350373/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14335387937/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (906803797/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (586258199/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp33 rp34 h1 h2
  have hx3 : (680387/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691261/524288) := imul_nn (680387/524288) (691261/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2679/2048) (5437/524288) (by norm_num) hx3
  have hc3 : (2496515729/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2696945363/10000000000) := cos_encl2 _ (2679/2048) (isub (2496515729/10000000000) (2696945363/10000000000) (imul_nn (2596660729/10000000000) (2596800363/10000000000) pt24.1 hd3.1 (by norm_num)) (imul_px (-20029/2000000) (20029/2000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (601843649/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2420969153/2500000000) := sin_encl2 _ (2679/2048) (iadd (601843649/625000000) (2420969153/2500000000) (imul_nn (1931285573/2000000000) (9656947131/10000000000) pt24.2 hd3.1 (by norm_num)) (imul_px (-26929481/10000000000) (26929481/10000000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (234608269/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1311479337/10000000000) := imul_nn (234608269/2000000000) (1311479337/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (282789119/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4709106921/10000000000) := imul_nn (282789119/625000000) (4709106921/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (7677695859/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7823433637/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9058644889/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9399172513/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp35 rp36 h1 h2
  have hx4 : (858379/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/524288) := imul_nn (858379/524288) (872181/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (845/512) (6901/524288) (by norm_num) hx4
  have hc4 : (-926312239/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-331912273/5000000000) := cos_encl2 _ (845/512) (isub (-926312239/10000000000) (-331912273/5000000000) (imul_py (-49693927/625000000) (-795033953/10000000000) pt25.1 hd4.1 (by norm_num)) (imul_px (-131209407/10000000000) (131209407/10000000000) pt25.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9957011297/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (997880609/1000000000) := sin_encl2 _ (845/512) (iadd (9957011297/10000000000) (997880609/1000000000) (imul_nn (155741827/156250000) (9968340459/10000000000) pt25.2 hd4.1 (by norm_num)) (imul_nx (-10465631/10000000000) (10465631/10000000000) pt25.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-37295439/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-255939269/10000000000) := imul_px (-37295439/1000000000) (-255939269/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (767790289/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4017694443/10000000000) := imul_nn (767790289/2000000000) (4017694443/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (936402333/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3078185601/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6448798167/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3354216739/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5 : (996517/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1012571/524288) := imul_nn (996517/524288) (1012571/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (981/512) (8027/524288) (by norm_num) hx5
  have hc5 : (-882025113/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-809890959/2500000000) := cos_encl2 _ (981/512) (isub (-882025113/2500000000) (-809890959/2500000000) (imul_py (-3384030453/10000000000) (-676726767/2000000000) pt26.1 hd5.1 (by norm_num)) (imul_px (-144069999/10000000000) (144069999/10000000000) pt26.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9357099283/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9461823121/10000000000) := sin_encl2 _ (981/512) (iadd (9357099283/10000000000) (9461823121/10000000000) (imul_nn (9408909763/10000000000) (9410012641/10000000000) pt26.2 hd5.1 (by norm_num)) (imul_nx (-647631/125000000) (647631/125000000) pt26.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-613496427/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-267845599/2500000000) := imul_px (-613496427/5000000000) (-267845599/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (3094562097/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3290606237/10000000000) := imul_nn (3094562097/10000000000) (3290606237/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (6877722237/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14319545609/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (15992158431/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16707473193/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-1230585951/2500000000) (-2149288199/5000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (9445368573/5000000000) (2506120979/1250000000) hT hI5 (by norm_num)
  have e3 := icmul (-613496427/1000000000) (-267845599/500000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (489589317/625000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (5196739727/5000000000) := iadd (489589317/625000000) (5196739727/5000000000) (iadd (6984196671/5000000000) (7875195717/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (507769337/312500000) (17183454731/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-5743193911/10000000000) (-4997549509/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (3094562097/2000000000) (3290606237/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (1198284277/2500000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (7453838157/10000000000) := isub (1198284277/2500000000) (7453838157/10000000000) (isub (21246168293/10000000000) (11463324321/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (489589317/625000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1198284277/2500000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (21/32) (11/16) (6/5) (5834733/16777216) (489589317/625000000) (1198284277/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (93/80) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  rcases le_total σ (21/32) with g1 | g1
  · 
    rcases le_total t (189/160) with g2 | g2
    · 
      rcases le_total σ (41/64) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (41/64) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (189/160) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      exact bx5 σ t g1 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (5/8) ≤ s.re → s.re ≤ (11/16) → (93/80) ≤ |s.im| → |s.im| ≤ (6/5) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c94
end EM

#print axioms EM.RB_T120_c94.zeta_ne_zero_rect
