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

namespace RB_kk_a90_T6_c47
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

theorem pt0 : ((-4643557/5000000) ≤ Real.cos (707/256) ∧ Real.cos (707/256) ≤ (-9287113999/10000000000)) ∧ ((3708033651/10000000000) ≤ Real.sin (707/256) ∧ Real.sin (707/256) ≤ (927008413/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 10 10 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (4495345/8388608) :=
  rpow_hi 2 (by norm_num) (9/10) 9 10 (4495345/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-3287196579/10000000000) ≤ Real.cos (8965/2048) ∧ Real.cos (8965/2048) ≤ (-1643598289/5000000000)) ∧ ((-2361068861/2500000000) ≤ Real.sin (8965/2048) ∧ Real.sin (8965/2048) ≤ (-9444275443/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 10 10 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (780227/2097152) :=
  rpow_hi 3 (by norm_num) (9/10) 9 10 (780227/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((7250097287/10000000000) ≤ Real.cos (707/128) ∧ Real.cos (707/128) ≤ (906262161/1250000000)) ∧ ((-860923281/1250000000) ≤ Real.sin (707/128) ∧ Real.sin (707/128) ≤ (-6887386247/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 10 10 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (4817993/16777216) :=
  rpow_hi 4 (by norm_num) (9/10) 9 10 (4817993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((9916379021/10000000000) ≤ Real.cos (13133/2048) ∧ Real.cos (13133/2048) ≤ (4958189511/5000000000)) ∧ ((32262857/250000000) ≤ Real.sin (13133/2048) ∧ Real.sin (13133/2048) ≤ (1290514281/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 10 10 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1970685/8388608) :=
  rpow_hi 5 (by norm_num) (9/10) 9 10 (1970685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1638706513/2500000000) ≤ Real.cos (14621/2048) ∧ Real.cos (14621/2048) ≤ (6554826053/10000000000)) ∧ ((3776051357/5000000000) ≤ Real.sin (14621/2048) ∧ Real.sin (14621/2048) ≤ (1510420543/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 10 10 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (3344907/16777216) :=
  rpow_hi 6 (by norm_num) (9/10) 9 10 (3344907/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((401577/4000000) ≤ Real.cos (15879/2048) ∧ Real.cos (15879/2048) ≤ (1003942501/10000000000)) ∧ ((1989895469/2000000000) ≤ Real.sin (15879/2048) ∧ Real.sin (15879/2048) ≤ (4974738673/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 7 (by norm_num) (1) 10 10 (2396743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1455801/8388608) :=
  rpow_hi 7 (by norm_num) (9/10) 9 10 (1455801/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1044845501/2500000000) ≤ Real.cos (2121/256) ∧ Real.cos (2121/256) ≤ (-4179382003/10000000000)) ∧ ((1816950919/2000000000) ≤ Real.sin (2121/256) ∧ Real.sin (2121/256) ≤ (9084754597/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 8 (by norm_num) (1) 10 10 (1048575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (2581899/16777216) :=
  rpow_hi 8 (by norm_num) (9/10) 9 10 (2581899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-7835835041/10000000000) ≤ Real.cos (17929/2048) ∧ Real.cos (17929/2048) ≤ (-3917917519/5000000000)) ∧ ((388304051/625000000) ≤ Real.sin (17929/2048) ∧ Real.sin (17929/2048) ≤ (6212864819/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1864133/16777216) ≤ (((9:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 9 (by norm_num) (1) 10 10 (1864133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (2322213/16777216) :=
  rpow_hi 9 (by norm_num) (9/10) 9 10 (2322213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-9687981293/10000000000) ≤ Real.cos (18789/2048) ∧ Real.cos (18789/2048) ≤ (-2421995319/2500000000)) ∧ ((2478511379/10000000000) ≤ Real.sin (18789/2048) ∧ Real.sin (18789/2048) ≤ (495702279/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (1677719/16777216) ≤ (((10:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 10 (by norm_num) (1) 10 10 (1677719/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (2112129/16777216) :=
  rpow_hi 10 (by norm_num) (9/10) 9 10 (2112129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-9916367583/10000000000) ≤ Real.cos (19567/2048) ∧ Real.cos (19567/2048) ≤ (-9916367503/10000000000)) ∧ ((-1290602669/10000000000) ≤ Real.sin (19567/2048) ∧ Real.sin (19567/2048) ≤ (-322650647/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1525199/16777216) ≤ (((11:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 11 (by norm_num) (1) 10 10 (1525199/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (969253/8388608) :=
  rpow_hi 11 (by norm_num) (9/10) 9 10 (969253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-555492939/625000000) ≤ Real.cos (20277/2048) ∧ Real.cos (20277/2048) ≤ (-4443943347/5000000000)) ∧ ((-458317251/1000000000) ≤ Real.sin (20277/2048) ∧ Real.sin (20277/2048) ≤ (-229158609/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1398099/16777216) ≤ (((12:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 12 (by norm_num) (1) 10 10 (1398099/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1792493/16777216) :=
  rpow_hi 12 (by norm_num) (9/10) 9 10 (1792493/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-280128617/400000000) ≤ Real.cos (10465/1024) ∧ Real.cos (10465/1024) ≤ (-1400642851/2000000000)) ∧ ((-178456919/250000000) ≤ Real.sin (10465/1024) ∧ Real.sin (10465/1024) ≤ (-7138275589/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1290553/16777216) ≤ (((13:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 13 (by norm_num) (1) 10 10 (1290553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (833953/8388608) :=
  rpow_hi 13 (by norm_num) (9/10) 9 10 (833953/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4621675213/10000000000) ≤ Real.cos (21535/2048) ∧ Real.cos (21535/2048) ≤ (-1155417889/2500000000)) ∧ ((-4433964913/5000000000) ≤ Real.sin (21535/2048) ∧ Real.sin (21535/2048) ≤ (-8867926169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (599185/8388608) ≤ (((14:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 14 (by norm_num) (1) 10 10 (599185/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (780145/8388608) :=
  rpow_hi 14 (by norm_num) (9/10) 9 10 (780145/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-1020459511/5000000000) ≤ Real.cos (11049/1024) ∧ Real.cos (11049/1024) ≤ (-2040908757/10000000000)) ∧ ((-9789524667/10000000000) ≤ Real.sin (11049/1024) ∧ Real.sin (11049/1024) ≤ (-4894757201/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1118479/16777216) ≤ (((15:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 15 (by norm_num) (1) 10 10 (1118479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1466353/16777216) :=
  rpow_hi 15 (by norm_num) (9/10) 9 10 (1466353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((256381423/5000000000) ≤ Real.cos (707/64) ∧ Real.cos (707/64) ≤ (512789149/10000000000)) ∧ ((-9986858881/10000000000) ≤ Real.sin (707/64) ∧ Real.sin (707/64) ≤ (-4993416289/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (524287/8388608) ≤ (((16:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 16 (by norm_num) (1) 10 10 (524287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1383607/16777216) :=
  rpow_hi 16 (by norm_num) (9/10) 9 10 (1383607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((577642039/2000000000) ≤ Real.cos (23119/2048) ∧ Real.cos (23119/2048) ≤ (288827271/1000000000)) ∧ ((-1914770511/2000000000) ≤ Real.sin (23119/2048) ∧ Real.sin (23119/2048) ≤ (-9573790039/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (986893/16777216) ≤ (((17:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 17 (by norm_num) (1) 10 10 (986893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1310137/16777216) :=
  rpow_hi 17 (by norm_num) (9/10) 9 10 (1310137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((2486688241/5000000000) ≤ Real.cos (23585/2048) ∧ Real.cos (23585/2048) ≤ (2486757683/5000000000)) ∧ ((-2168897727/2500000000) ≤ Real.sin (23585/2048) ∧ Real.sin (23585/2048) ≤ (-8675452023/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (932065/16777216) ≤ (((18:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 18 (by norm_num) (1) 10 10 (932065/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (311111/4194304) :=
  rpow_hi 18 (by norm_num) (9/10) 9 10 (311111/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((1678933909/2500000000) ≤ Real.cos (24027/2048) ∧ Real.cos (24027/2048) ≤ (3358013757/5000000000)) ∧ ((-3704675341/5000000000) ≤ Real.sin (24027/2048) ∧ Real.sin (24027/2048) ≤ (-1852264701/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (883009/16777216) ≤ (((19:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 19 (by norm_num) (1) 10 10 (883009/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1185339/16777216) :=
  rpow_hi 19 (by norm_num) (9/10) 9 10 (1185339/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((8077873087/10000000000) ≤ Real.cos (24445/2048) ∧ Real.cos (24445/2048) ≤ (2019613737/2500000000)) ∧ ((-1178897601/2000000000) ≤ Real.sin (24445/2048) ∧ Real.sin (24445/2048) ≤ (-184184567/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (419429/8388608) ≤ (((20:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 20 (by norm_num) (1) 10 10 (419429/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1131863/16777216) :=
  rpow_hi 20 (by norm_num) (9/10) 9 10 (1131863/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((9063673197/10000000000) ≤ Real.cos (24843/2048) ∧ Real.cos (24843/2048) ≤ (453239167/500000000)) ∧ ((-4223797219/10000000000) ≤ Real.sin (24843/2048) ∧ Real.sin (24843/2048) ≤ (-1055671769/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (798913/16777216) ≤ (((21:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 21 (by norm_num) (1) 10 10 (798913/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1083237/16777216) :=
  rpow_hi 21 (by norm_num) (9/10) 9 10 (1083237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (9/10) ≤ σ) (h2 : σ ≤ (1)) (h3 : (63/16) ≤ t) (h4 : t ≤ (129/32)) : ZC σ t := by
  refine ⟨21, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (63/16) ≤ t ∧ t ≤ (129/32) := ⟨h3, h4⟩
  have hM : (-1/10) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4495345/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (44715/16384) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (45781/16384) := imul_nn (44715/16384) (45781/16384) hT hL2 (by norm_num)
  have hd2 := dtrig _ (707/256) (533/16384) (by norm_num) hx2
  have hc2 : (-9407742781/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2290392719/2500000000) := cos_encl2 _ (707/256) (isub (-9407742781/10000000000) (-2290392719/2500000000) (imul_py (-4643557/5000000) (-9282199657/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-120628781/10000000000) (120628781/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (850986389/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (802031923/2000000000) := sin_encl2 _ (707/256) (iadd (850986389/2500000000) (802031923/2000000000) (imul_nn (3706071519/10000000000) (927008413/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-302125963/10000000000) (302125963/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-2520742981/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-916156869/2000000000) := imul_px (-2520742981/5000000000) (-916156869/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (425493093/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (107449597/500000000) := imul_nn (425493093/2500000000) (107449597/500000000) hp2 hs2 (by norm_num)
  have hS2 : (2479257019/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1083843131/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (425493093/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (107449597/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (780227/2097152) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (4535915/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (4644245/1048576) := imul_nn (4535915/1048576) (4644245/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (8965/2048) (54165/1048576) (by norm_num) hx3
  have hc3 : (-3775047893/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-139747981/500000000) := cos_encl2 _ (8965/2048) (isub (-3775047893/10000000000) (-139747981/500000000) (imul_py (-3287196579/10000000000) (-1641405467/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-243925657/5000000000) (243925657/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (-9614078113/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4630936303/5000000000) := sin_encl2 _ (8965/2048) (iadd (-9614078113/10000000000) (-4630936303/5000000000) (imul_py (-2361068861/2500000000) (-377267011/400000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-169802669/10000000000) (169802669/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (-280894689/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-931652817/10000000000) := imul_px (-280894689/2000000000) (-931652817/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-3576833403/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-154364479/500000000) := imul_px (-3576833403/10000000000) (-154364479/500000000) hp3 hs3 (by norm_num)
  have hS3 : (3554040593/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2243781419/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1874861031/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-23457441/250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4817993/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (5723521/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (5859967/1048576) := imul_nn (5723521/1048576) (5859967/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (707/128) (68223/1048576) (by norm_num) hx4
  have hc4 : (1696660313/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3849104007/5000000000) := cos_encl2 _ (707/128) (isub (1696660313/2500000000) (3849104007/5000000000) (imul_nn (3617375989/5000000000) (906262161/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-224055363/5000000000) (224055363/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (-7359095869/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3200549509/5000000000) := sin_encl2 _ (707/128) (iadd (-7359095869/10000000000) (-3200549509/5000000000) (imul_py (-860923281/1250000000) (-6872808639/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-471709621/10000000000) (471709621/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1696659503/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2210731049/10000000000) := imul_nn (1696659503/10000000000) (2210731049/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-10566733/50000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1600273991/10000000000) := imul_px (-10566733/50000000) (-1600273991/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (82042189/156250000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6698293887/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3988207631/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2538571631/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1970685/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (3322491/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3401605/524288) := imul_nn (3322491/524288) (3401605/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (13133/2048) (39557/524288) (by norm_num) hx5
  have hc5 : (9790786279/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (10013747021/10000000000) := cos_encl2 _ (13133/2048) (isub (9790786279/10000000000) (10013747021/10000000000) (imul_nn (4944077139/5000000000) (4958189511/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-97367999/10000000000) (97367999/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (26933017/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1019347531/5000000000) := sin_encl2 _ (13133/2048) (iadd (26933017/500000000) (1019347531/5000000000) (imul_nn (1286841121/10000000000) (1290514281/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-748180781/10000000000) (748180781/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1958155971/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2352469093/10000000000) := imul_nn (1958155971/10000000000) (2352469093/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (107731997/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (95787663/2000000000) := imul_nn (107731997/10000000000) (95787663/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (7208856067/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (452538149/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1940237817/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-514908329/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3344907/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (7397759/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (7574145/1048576) := imul_nn (7397759/1048576) (7574145/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (14621/2048) (88193/1048576) (by norm_num) hx6
  have hc6 : (737056717/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (719001377/1000000000) := cos_encl2 _ (14621/2048) (isub (737056717/1250000000) (719001377/1000000000) (imul_nn (6531641453/10000000000) (6554826053/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-635187717/10000000000) (635187717/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (6974081349/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4051706043/5000000000) := sin_encl2 _ (14621/2048) (iadd (6974081349/10000000000) (4051706043/5000000000) (imul_nn (11758423/15625000) (1510420543/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-551309371/10000000000) (551309371/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (122842669/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1433487379/10000000000) := imul_nn (122842669/1250000000) (1433487379/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (581172891/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1615593423/10000000000) := imul_nn (581172891/5000000000) (1615593423/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (8191597419/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (10484250359/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-679532463/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-444039893/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1455801/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (8034211/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (8225885/1048576) := imul_nn (8034211/1048576) (8225885/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (15879/2048) (95837/1048576) (by norm_num) hx7
  have hc7 : (90394079/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1913297723/10000000000) := cos_encl2 _ (15879/2048) (isub (90394079/10000000000) (1913297723/10000000000) (imul_nn (999749301/10000000000) (1003942501/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-454677611/5000000000) (454677611/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (392646537/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (5020617483/5000000000) := sin_encl2 _ (15879/2048) (iadd (392646537/400000000) (5020617483/5000000000) (imul_nn (1981584209/2000000000) (4974738673/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-4587881/500000000) (4587881/500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (3228357/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (332043259/10000000000) := imul_nn (3228357/2500000000) (332043259/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (701153903/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (217825769/1250000000) := imul_nn (701153903/5000000000) (217825769/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (8204510847/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5408146809/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-657911023/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1298566259/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2581899/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (4292641/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (4394975/524288) := imul_nn (4292641/524288) (4394975/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2121/256) (51167/524288) (by norm_num) hx8
  have hc8 : (-5065993253/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-818216897/2500000000) := cos_encl2 _ (2121/256) (isub (-5065993253/10000000000) (-818216897/2500000000) (imul_py (-1044845501/2500000000) (-4159478837/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-886611249/10000000000) (886611249/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4316805609/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9492634311/10000000000) := sin_encl2 _ (2121/256) (iadd (4316805609/5000000000) (9492634311/10000000000) (imul_nn (2260372733/2500000000) (9084754597/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-203939857/5000000000) (203939857/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-31184871/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-204554029/5000000000) := imul_px (-31184871/400000000) (-204554029/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1079200373/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (365212903/2500000000) := imul_nn (1079200373/10000000000) (365212903/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (464055567/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (260179639/250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-236621673/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2759417871/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1864133/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2322213/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (9071469/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (9287827/1048576) := imul_nn (9071469/1048576) (9287827/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (17929/2048) (108179/1048576) (by norm_num) hx9
  have hc9 : (-8476800983/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7153168583/10000000000) := cos_encl2 _ (17929/2048) (isub (-8476800983/10000000000) (-7153168583/10000000000) (imul_py (-7835835041/10000000000) (-311765381/400000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-320482971/5000000000) (320482971/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6714247/12500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7021268597/10000000000) := sin_encl2 _ (17929/2048) (iadd (6714247/12500000) (7021268597/10000000000) (imul_nn (3089900689/5000000000) (6212864819/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-404201889/5000000000) (404201889/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-146664213/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-794795609/10000000000) := imul_px (-146664213/1250000000) (-794795609/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (596821279/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (971846653/10000000000) := imul_nn (596821279/10000000000) (971846653/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (781446921/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9612389951/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (180099803/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (932816131/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1677719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2112129/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (9506743/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (9733193/1048576) := imul_nn (9506743/1048576) (9733193/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (18789/2048) (113225/1048576) (by norm_num) hx10
  have hc10 : (-1991122079/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9363873027/10000000000) := cos_encl2 _ (18789/2048) (isub (-1991122079/2000000000) (-9363873027/10000000000) (imul_py (-9687981293/10000000000) (-9631502129/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-133814551/5000000000) (133814551/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (708978039/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3524617431/10000000000) := sin_encl2 _ (18789/2048) (iadd (708978039/5000000000) (3524617431/10000000000) (imul_nn (1232031057/5000000000) (495702279/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-261526509/2500000000) (261526509/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1253338661/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-936385851/10000000000) := imul_px (-1253338661/10000000000) (-936385851/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (35448847/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (443723601/10000000000) := imul_nn (35448847/2500000000) (443723601/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (4998236707/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (86760041/100000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (250997497/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6679981/16000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1525199/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (969253/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (9900353/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (10136255/1048576) := imul_nn (9900353/1048576) (10136255/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (19567/2048) (117951/1048576) (by norm_num) hx11
  have hc11 : (-10061543399/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1941690871/2000000000) := cos_encl2 _ (19567/2048) (isub (-10061543399/10000000000) (-1941690871/2000000000) (imul_py (-9916367583/10000000000) (-9853630171/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_nx (-18146977/1250000000) (18146977/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (-601515879/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-166976557/10000000000) := sin_encl2 _ (19567/2048) (iadd (-601515879/2500000000) (-166976557/10000000000) (imul_py (-1290602669/10000000000) (-320609351/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-1115460847/10000000000) (1115460847/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-145318823/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-882585339/10000000000) := imul_px (-145318823/1250000000) (-882585339/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-278006111/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-7589831/5000000000) := imul_px (-278006111/10000000000) (-7589831/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (3835686123/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (7793418761/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (223988883/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4159808463/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1398099/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1792493/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (10259603/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (10504045/1048576) := imul_nn (10259603/1048576) (10504045/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (20277/2048) (122221/1048576) (by norm_num) hx12
  have hc12 : (-235552429/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8293301111/10000000000) := cos_encl2 _ (20277/2048) (isub (-235552429/250000000) (-8293301111/10000000000) (imul_py (-555492939/625000000) (-8827511247/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-66776267/1250000000) (66776267/1250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (-5619135989/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-703215039/2000000000) := sin_encl2 _ (20277/2048) (iadd (-5619135989/10000000000) (-703215039/2000000000) (imul_py (-458317251/1000000000) (-2276019337/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-1035963479/10000000000) (1035963479/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1006665421/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-86388409/1250000000) := imul_px (-1006665421/10000000000) (-86388409/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-120070719/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-293005777/10000000000) := imul_px (-120070719/2000000000) (-293005777/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1414510351/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (7102311489/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-47045589/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1933401343/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1290553/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (833953/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (82735/8192) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (84705/8192) := imul_nn (82735/8192) (84705/8192) hT hL13 (by norm_num)
  have hd13 := dtrig _ (10465/1024) (985/8192) (by norm_num) hx13
  have hc13 : (-314460661/400000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6094288743/10000000000) := cos_encl2 _ (10465/1024) (isub (-314460661/400000000) (-6094288743/10000000000) (imul_py (-280128617/400000000) (-6952589843/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-8583011/100000000) (8583011/100000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (-3990169093/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6244613427/10000000000) := sin_encl2 _ (10465/1024) (iadd (-3990169093/5000000000) (-6244613427/10000000000) (imul_py (-178456919/250000000) (-7086674853/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-421030713/5000000000) (421030713/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-781552231/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-468790687/10000000000) := imul_px (-781552231/10000000000) (-468790687/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-9917061/125000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-96070821/2000000000) := imul_px (-9917061/125000000) (-96070821/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (2047468471/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (3316760401/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-146216199/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3386448581/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (599185/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (780145/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (10896055/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (11155785/1048576) := imul_nn (10896055/1048576) (11155785/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (21535/2048) (129865/1048576) (by norm_num) hx14
  have hc14 : (-2859979351/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-871985797/2500000000) := cos_encl2 _ (21535/2048) (isub (-2859979351/5000000000) (-871985797/2500000000) (imul_py (-4621675213/10000000000) (-4586226677/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-1098283489/10000000000) (1098283489/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-1180039911/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-65820209/80000000) := sin_encl2 _ (21535/2048) (iadd (-1180039911/1250000000) (-65820209/80000000) (imul_py (-4433964913/5000000000) (-8799915587/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-286194731/5000000000) (286194731/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-265979599/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-31142283/1250000000) := imul_px (-265979599/5000000000) (-31142283/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-877954709/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-73459897/1250000000) := imul_px (-877954709/10000000000) (-73459897/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (1515509273/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (3192191269/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-2047684301/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (559753881/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1118479/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1466353/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (11180911/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (11447441/1048576) := imul_nn (11180911/1048576) (11447441/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (11049/1024) (133265/1048576) (by norm_num) hx15
  have hc15 : (-1642541747/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-31210467/400000000) := cos_encl2 _ (11049/1024) (isub (-1642541747/5000000000) (-31210467/400000000) (imul_py (-1020459511/5000000000) (-2024426147/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-155520559/1250000000) (155520559/1250000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-10048907939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1890213981/2000000000) := sin_encl2 _ (11049/1024) (iadd (-10048907939/10000000000) (-1890213981/2000000000) (imul_py (-9789524667/10000000000) (-9710453177/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-32422909/1250000000) (32422909/1250000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-14356053/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-13004337/2500000000) := imul_px (-14356053/500000000) (-13004337/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-439144561/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-315035081/5000000000) := imul_px (-439144561/5000000000) (-315035081/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1228388213/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (633236519/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-2925973423/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (2168699243/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (524287/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1383607/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (11447043/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (11719933/1048576) := imul_nn (11447043/1048576) (11719933/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (707/64) (136445/1048576) (by norm_num) hx16
  have hc16 : (-791109221/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (906160047/5000000000) := cos_encl2 _ (707/64) (isub (-791109221/10000000000) (906160047/5000000000) (imul_nn (127105431/2500000000) (512789149/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-259906189/2000000000) (259906189/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-628349069/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1967111287/2000000000) := sin_encl2 _ (707/64) (iadd (-628349069/625000000) (-1967111287/2000000000) (imul_py (-9986858881/10000000000) (-4951141329/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-66726223/10000000000) (66726223/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-32621153/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (74730479/5000000000) := imul_px (-32621153/5000000000) (74730479/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-82911317/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-38420069/625000000) := imul_px (-82911317/1000000000) (-38420069/625000000) hp16 hs16 (by norm_num)
  have hS16 : (1163145907/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1620456537/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-3755086593/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1553978139/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (986893/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1310137/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (11697659/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (11976197/1048576) := imul_nn (11697659/1048576) (11976197/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (23119/2048) (139269/1048576) (by norm_num) hx17
  have hc17 : (1591162619/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (831969131/2000000000) := cos_encl2 _ (23119/2048) (isub (1591162619/10000000000) (831969131/2000000000) (imul_nn (715683891/2500000000) (288827271/1000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-254314589/2000000000) (254314589/2000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-9957465047/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-364229387/400000000) := sin_encl2 _ (23119/2048) (iadd (-9957465047/10000000000) (-364229387/400000000) (imul_py (-1914770511/2000000000) (-9489347167/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-95903123/2500000000) (95903123/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (18719521/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (32484339/1000000000) := imul_nn (18719521/2000000000) (32484339/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (-38879047/500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-267815167/5000000000) := imul_px (-38879047/500000000) (-267815167/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (157092939/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3403334769/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (-4532667533/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (203669561/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (932065/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (311111/4194304) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (5966615/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (6108905/524288) := imul_nn (5966615/524288) (6108905/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (23585/2048) (71145/524288) (by norm_num) hx18
  have hc18 : (1875161711/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (1230155693/2000000000) := cos_encl2 _ (23585/2048) (isub (1875161711/5000000000) (1230155693/2000000000) (imul_nn (4927586521/10000000000) (2486757683/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-1177263099/10000000000) (1177263099/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-9350488581/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7920679317/10000000000) := sin_encl2 _ (23585/2048) (iadd (-9350488581/10000000000) (-7920679317/10000000000) (imul_py (-2168897727/2500000000) (-859557699/1000000000) pt48.2 hd18.1 (by norm_num)) (imul_px (-674897673/10000000000) (674897673/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (208350729/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (91246359/2000000000) := imul_nn (208350729/10000000000) (91246359/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (-693569149/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-440036533/10000000000) := imul_px (-693569149/10000000000) (-440036533/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1465094241/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (7262901333/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (-2613118341/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (72288909/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (883009/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1185339/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (12156905/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (12446743/1048576) := imul_nn (12156905/1048576) (12446743/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (24027/2048) (144919/1048576) (by norm_num) hx19
  have hc19 : (1125516911/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (387002037/500000000) := cos_encl2 _ (24027/2048) (isub (1125516911/2000000000) (387002037/500000000) (imul_nn (6651597781/10000000000) (3358013757/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-512006613/5000000000) (512006613/5000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-8337542813/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1602526829/2500000000) := sin_encl2 _ (24027/2048) (iadd (-8337542813/10000000000) (-1602526829/2500000000) (imul_py (-3704675341/5000000000) (-7338299447/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_px (-928192131/10000000000) (928192131/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (148093933/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (109369423/2000000000) := imul_nn (148093933/5000000000) (109369423/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-294530829/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-84343291/2500000000) := imul_px (-294530829/5000000000) (-84343291/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (1761282107/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (244054639/312500000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (-290764917/500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (60234527/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (419429/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1131863/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (12368503/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (12663177/1048576) := imul_nn (12368503/1048576) (12663177/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (24445/2048) (147337/1048576) (by norm_num) hx20
  have hc20 : (28007371/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (71253587/80000000) := cos_encl2 _ (24445/2048) (isub (28007371/39062500) (71253587/80000000) (imul_nn (7998130403/10000000000) (2019613737/2500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-828243427/10000000000) (828243427/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-7029603931/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4700607093/10000000000) := sin_encl2 _ (24445/2048) (iadd (-7029603931/10000000000) (-4700607093/10000000000) (imul_py (-1178897601/2000000000) (-5835723019/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_px (-567557963/5000000000) (567557963/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (11202911/312500000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (600884101/10000000000) := imul_nn (11202911/312500000) (600884101/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-474247253/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-23502957/1000000000) := imul_px (-474247253/10000000000) (-23502957/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (2119775259/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (8410632549/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (-6289545593/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2954269/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (798913/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1083237/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (1571227/131072) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1608677/131072) := imul_nn (1571227/131072) (1608677/131072) hT hL21 (by norm_num)
  have hd21 := dtrig _ (24843/2048) (18725/131072) (by norm_num) hx21
  have hc21 : (16343299/19531250) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (4834098377/5000000000) := cos_encl2 _ (24843/2048) (isub (16343299/19531250) (4834098377/5000000000) (imul_nn (4485591251/5000000000) (453239167/500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-301706707/5000000000) (301706707/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-1379698977/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-288459777/1000000000) := sin_encl2 _ (24843/2048) (iadd (-1379698977/2500000000) (-288459777/1000000000) (imul_py (-4223797219/10000000000) (-4179596459/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-1294998689/10000000000) (1294998689/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (398464173/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (156059093/2500000000) := imul_nn (398464173/10000000000) (156059093/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-178163169/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-68680723/5000000000) := imul_px (-178163169/5000000000) (-68680723/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (314779929/1250000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (9034868921/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-6645871931/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-32863227/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_py (-903486893/10000000000) (0) hM hS21 (by norm_num)
  have e2 := imul_px (-13395585611/5000000000) (-20703833/400000000) hT hI21 (by norm_num)
  have e3 := icmul (8367747633/10000000000) (3277240953/2500000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-9663455241/5000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (12591367987/10000000000) := iadd (-9663455241/5000000000) (12591367987/10000000000) (iadd (-5538931623/2000000000) (-20703833/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9915567763/10000000000) (18210907669/5000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (0) (332293597/5000000000) hM hI21 (by norm_num)
  have f3 := icmul (-3741426549/5000000000) (-1442295183/5000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (2427114187/2000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (10976167109/2500000000) := isub (2427114187/2000000000) (10976167109/2500000000) (isub (9250980569/10000000000) (18210907669/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (0)^2 ≤ PRe 21 σ t ^ 2 := sq_lo_zero
  have hdI : (2427114187/2000000000)^2 ≤ PIm 21 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 21 σ t (9/10) (1) (129/32) (1083237/16777216) (0) (2427114187/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (9/10) ≤ σ) (h2 : σ ≤ (1)) (h3 : (63/16) ≤ t) (h4 : t ≤ (129/32)) : ZC σ t := by
  exact bx0 σ t h1 h2 h3 h4

theorem zeta_ne_zero_rect (s : ℂ) : (9/10) ≤ s.re → s.re < 1 → (63/16) ≤ |s.im| → |s.im| ≤ (129/32) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) h2 (cover s.re |s.im| h1 h2.le h0 h3)

end RB_kk_a90_T6_c47
end EM

#print axioms EM.RB_kk_a90_T6_c47.zeta_ne_zero_rect
