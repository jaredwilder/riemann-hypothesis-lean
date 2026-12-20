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

theorem emD_bound_strict (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ < ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at hs0)
  rw [emD_integral a ha s hs, norm_mul]
  apply mul_lt_mul_of_pos_left _ hsn
  have hc1 : ContinuousOn (fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact ((continuousAt_id.sub continuousAt_const).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne'))).continuousWithinAt
  have hc2 : ContinuousOn (fun u : ℝ => u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hu.1])]
      have : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [this]))
    (hc1.intervalIntegrable_of_Icc (by linarith))
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show a < a + 1 by linarith) hc1 hc2
    (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
      nlinarith [hu.2])
    ⟨a, ⟨le_rfl, by linarith⟩, by simp; positivity⟩
  refine lt_of_le_of_lt hle (lt_of_lt_of_le hlt (le_of_eq ?_))
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
  have : -(s.re + 1) + 1 = -s.re := by ring
  rw [this]
  field_simp
  ring

theorem emTail_bound_strict (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ < ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold emTail
  refine lt_of_le_of_lt (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm) ?_
  have h0 : ‖emD ((N:ℝ) + (0:ℕ)) s‖ <
      ‖s‖ / s.re * (((N:ℝ) + (0:ℕ)) ^ (-s.re) - ((N:ℝ) + (0+1:ℕ)) ^ (-s.re)) := by
    have := emD_bound_strict ((N:ℝ) + (0:ℕ)) (by simp; linarith) s hs0 hs
    refine this.trans_le (le_of_eq ?_)
    push_cast; ring_nf
  refine lt_of_lt_of_le (Summable.tsum_lt_tsum (i := 0) (emD_shift_bound N hN s hs0 hs) h0
    (emTail_summable N hN s hs0 hs).norm (ht.1.mul_left _)) (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

/-- R3 (general form): ζ(s) ≠ 0 when 0 < Re s, s ≠ 1 and ‖s - 1‖ ≤ Re s. -/
theorem zeta_ne_zero_of_norm_sub_one_le (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ ≤ s.re) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_bound_strict 1 le_rfl s h0 h1
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1]
    field_simp
    ring
  rw [hT, norm_div] at hb
  simp at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_lt_div_iff₀ hn1 h0] at hb
  nlinarith

/-- R3 (THE CARVE): a parabola-shaped zero-free region inside Q. -/
theorem zeta_ne_zero_parabola (s : ℂ) (h1 : 1 / 2 < s.re) (h2 : s.re < 1)
    (h3 : s.im ^ 2 ≤ 2 * s.re - 1) : riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_norm_sub_one_le s (by linarith) hs1
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hn := norm_nonneg (s - 1)
  nlinarith

theorem emD_bound_half (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * (a ^ (-(s.re + 1)) / 2) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => (u - a) * a ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hu.1])]
      have : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [this]
      have h1 : u ^ (-(s.re + 1)) ≤ a ^ (-(s.re + 1)) :=
        Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)
      have h2 : 0 ≤ u - a := by linarith [hu.1]
      exact mul_le_mul_of_nonneg_left h1 h2))
    (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _)
  refine hle.trans (le_of_eq ?_)
  have hI : ∫ x in a..(a+1), (x - a) = 1/2 := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => x)]
    simp [integral_id]
  rw [intervalIntegral.integral_mul_const, hI]
  ring

theorem pgen_tele (σ : ℝ) (hσ : 0 < σ) (n : ℝ) (hn : 1 ≤ n) :
    (n + 1) ^ (-(σ+1)) ≤ (n ^ (-σ) - (n + 1) ^ (-σ)) / σ := by
  have hc : ContinuousOn (fun u : ℝ => u ^ (-(σ+1))) (Set.uIcc n (n+1)) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := by linarith [hu.1]
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show n ≤ n + 1 by linarith)
    (intervalIntegrable_const (c := (n + 1) ^ (-(σ+1)))) hc.intervalIntegrable
    (fun u hu => Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) hu.2 (by linarith))
  rw [intervalIntegral.integral_const, integral_rpow (Or.inr ⟨by intro h; linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)] at hmono
  have e : -(σ+1) + 1 = -σ := by ring
  rw [e] at hmono
  simp only [add_sub_cancel_left, smul_eq_mul, one_mul] at hmono
  have e2 : ((n + 1) ^ (-σ) - n ^ (-σ)) / (-σ) = (n ^ (-σ) - (n + 1) ^ (-σ)) / σ := by
    rw [div_neg, ← neg_div, neg_sub]
  linarith

theorem sumgen (σ : ℝ) (hσ : 0 < σ) : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(σ+1))) ∧
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(σ+1)) ≤ 1 + 1 / σ := by
  have hs : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(σ+1))) := by
    have h := (Real.summable_nat_rpow (p := -(σ+1))).2 (by linarith)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  refine ⟨hs, ?_⟩
  have ht := tele_real 1 le_rfl σ hσ
  have hsplit := hs.sum_add_tsum_nat_add 1
  have hb : ∀ k : ℕ, ((((k + 1 : ℕ) : ℝ)) + 1) ^ (-(σ+1)) ≤
      1 / σ * ((((1:ℕ):ℝ) + k) ^ (-σ) - (((1:ℕ):ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele σ hσ ((1:ℝ) + k) (by linarith)
    have e1 : (((k + 1 : ℕ) : ℝ)) + 1 = (1:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((1:ℕ):ℝ) + (k+1:ℕ)) = (1:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((1:ℕ):ℝ) + k) = (1:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3]
    rw [one_div_mul_eq_div]
    exact this
  have hs2 : Summable (fun k : ℕ => ((((k + 1 : ℕ) : ℝ)) + 1) ^ (-(σ+1))) :=
    (summable_nat_add_iff 1).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 (ht.1.mul_left (1 / σ))
  rw [tsum_mul_left, ht.2] at hle
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(σ+1)) = 1 := by simp
  rw [f0]
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hle
  linarith
theorem sumgen2 (σ : ℝ) (hσ : 0 < σ) :
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(σ+1)) ≤ 1 + 2 ^ (-(σ+1)) + 2 ^ (-σ) / σ := by
  have hs := (sumgen σ hσ).1
  have ht := tele_real 2 (by norm_num) σ hσ
  have hsplit := hs.sum_add_tsum_nat_add 2
  have hb : ∀ k : ℕ, ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(σ+1)) ≤
      1 / σ * ((((2:ℕ):ℝ) + k) ^ (-σ) - (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele σ hσ ((2:ℝ) + k) (by linarith)
    have e1 : (((k + 2 : ℕ) : ℝ)) + 1 = (2:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((2:ℕ):ℝ) + (k+1:ℕ)) = (2:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((2:ℕ):ℝ) + k) = (2:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3, one_div_mul_eq_div]
    exact this
  have hs2 : Summable (fun k : ℕ => ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(σ+1))) :=
    (summable_nat_add_iff 2).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 (ht.1.mul_left (1 / σ))
  rw [tsum_mul_left, ht.2] at hle
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(σ+1)) = 1 := by simp
  have f1 : (((1:ℕ):ℝ) + 1) ^ (-(σ+1)) = 2 ^ (-(σ+1)) := by norm_num
  rw [f0, f1]
  have : 1 / σ * ((2:ℕ):ℝ) ^ (-σ) = 2 ^ (-σ) / σ := by push_cast; ring
  linarith
end EM

namespace RCL

/-- log(1-x) enclosure from the Mercator series (Mathlib's abs_log_sub_add_sum_range_le). -/
theorem log_one_sub_encl (x : ℝ) (n : ℕ) (h0 : 0 ≤ x) (h1 : x < 1) (lo hi : ℝ)
    (hlo : lo ≤ -(∑ i ∈ Finset.range n, x^(i+1)/(i+1)) - x^(n+1)/(1-x))
    (hhi : -(∑ i ∈ Finset.range n, x^(i+1)/(i+1)) + x^(n+1)/(1-x) ≤ hi) :
    lo ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ hi := by
  have hx : |x| < 1 := by rw [abs_of_nonneg h0]; exact h1
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [abs_of_nonneg h0] at h
  have := abs_le.1 h
  constructor <;> linarith [this.1, this.2]

theorem log3_encl : (10986122883/10000000000 : ℝ) < Real.log 3 ∧ Real.log 3 < 10986122890/10000000000 := by
  have e := log_one_sub_encl (1/3) 40 (by norm_num) (by norm_num) (-(4054651081081644/10000000000000000)) (-(4054651081081643/10000000000000000))
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h23 : Real.log (1 - 1/3) = Real.log 2 - Real.log 3 := by
    rw [show (1:ℝ) - 1/3 = 2/3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  rw [h23] at e
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  constructor <;> linarith [e.1, e.2]


theorem log5_encl : (16094379118/10000000000 : ℝ) < Real.log 5 ∧ Real.log 5 < 16094379131/10000000000 := by
  have e := log_one_sub_encl (1/5) 40 (by norm_num) (by norm_num) (-(2231435513142098/10000000000000000)) (-(2231435513142097/10000000000000000))
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h : Real.log (1 - 1/5) = 2 * Real.log 2 - Real.log 5 := by
    rw [show (1:ℝ) - 1/5 = 2^2/5 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  rw [h] at e
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  constructor <;> linarith [e.1, e.2]

theorem log7_encl : (19459101482/10000000000 : ℝ) < Real.log 7 ∧ Real.log 7 < 19459101499/10000000000 := by
  have e := log_one_sub_encl (1/8) 40 (by norm_num) (by norm_num) (-(1335313926245227/10000000000000000)) (-(1335313926245226/10000000000000000))
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h : Real.log (1 - 1/8) = Real.log 7 - 3 * Real.log 2 := by
    rw [show (1:ℝ) - 1/8 = 7/2^3 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  rw [h] at e
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  constructor <;> linarith [e.1, e.2]

end RCL

namespace EM
open Complex

noncomputable def Rr (σ t : ℝ) : ℝ := (σ-1) + (2:ℝ)^(-σ)*((σ+1)*Real.cos (t*Real.log 2) + t*Real.sin (t*Real.log 2))
noncomputable def Ii (σ t : ℝ) : ℝ := t + (2:ℝ)^(-σ)*(t*Real.cos (t*Real.log 2) - (σ+1)*Real.sin (t*Real.log 2))
def CN2 (σ t : ℝ) : Prop := (σ^2+t^2)*((σ-1)^2+t^2)*((2:ℝ)^(-σ))^2 < σ^2*(Rr σ t^2 + Ii σ t^2)

theorem CN2_of_abs (σ t : ℝ) (h : CN2 σ |t|) : CN2 σ t := by
  unfold CN2 Rr Ii at *
  rcases abs_cases t with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1] at h; exact h
  · rw [h1] at h
    simp only [neg_mul, Real.cos_neg, Real.sin_neg, sq_abs, neg_sq] at h ⊢
    nlinarith [h]

theorem w_eq (s : ℂ) : (2:ℂ)^(-s) = ⟨(2:ℝ)^(-s.re)*Real.cos (s.im*Real.log 2), -((2:ℝ)^(-s.re)*Real.sin (s.im*Real.log 2))⟩ := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num)]
  have hre : (Complex.log 2).re = Real.log 2 := by
    rw [Complex.log_re]; simp
  have him : (Complex.log 2).im = 0 := by
    rw [Complex.log_im]; simpa using Complex.arg_ofReal_of_nonneg (x := 2) (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Complex.ext
  · simp [Complex.exp_re, hre, him, mul_comm]
  · simp [Complex.exp_im, hre, him, mul_comm]
theorem zeta_ne_zero_N2 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) (hC : CN2 s.re s.im) :
    riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_of_main_gt 2 (by norm_num) s h0 h1
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  set w : ℂ := (2:ℂ)^(-s) with hw
  have h2 : (2:ℂ)^(1-s) = 2*w := by
    rw [hw, Complex.cpow_sub _ _ (by norm_num), Complex.cpow_neg, Complex.cpow_one]; ring
  have h3 : (1:ℂ)/(((1:ℕ):ℂ)+1)^s = w := by
    rw [hw, Complex.cpow_neg]; norm_num
  have hsum : ∑ n ∈ Finset.range 2, 1 / ((n : ℂ) + 1) ^ s + ((2:ℕ) : ℂ) ^ (1 - s) / (s - 1)
      = ((s - 1) + w * (s + 1)) / (s - 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_ofNat, h2]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one] 
    rw [h3]
    field_simp
    ring
  rw [hsum, norm_div]
  have hwre : w.re = (2:ℝ)^(-s.re)*Real.cos (s.im*Real.log 2) := by rw [hw, w_eq]
  have hwim : w.im = -((2:ℝ)^(-s.re)*Real.sin (s.im*Real.log 2)) := by rw [hw, w_eq]
  have hQ : ‖(s - 1) + w * (s + 1)‖^2 = Rr s.re s.im ^2 + Ii s.re s.im ^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im, hwre, hwim]
    unfold Rr Ii
    ring
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hun : 0 < ‖s - 1‖ := norm_pos_iff.2 hu
  simp only [Nat.cast_ofNat]
  rw [div_lt_div_iff₀ h0 hun]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  have : (‖s‖ * 2 ^ (-s.re) * ‖s - 1‖)^2 = (s.re^2 + s.im^2) * ((s.re-1)^2 + s.im^2) * ((2:ℝ)^(-s.re))^2 := by
    rw [mul_pow, mul_pow, hs2, hu2]; ring
  rw [this, mul_pow, hQ]
  unfold CN2 at hC
  linarith
theorem two_rpow_lo (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : q^m * 2^k ≤ 1) :
    q ≤ (2:ℝ)^(-((k:ℝ)/m)) := by
  have h2 : (0:ℝ) < 2^k := by positivity
  have e : ((2:ℝ)^(-((k:ℝ)/m)))^m = 1 / 2^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]; simp
  have hp : 0 ≤ (2:ℝ)^(-((k:ℝ)/m)) := by positivity
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hp (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : q^m ≤ 1 / 2^k := by rw [le_div_iff₀ h2]; exact h
  linarith

theorem two_rpow_hi (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : 1 ≤ q^m * 2^k) :
    (2:ℝ)^(-((k:ℝ)/m)) ≤ q := by
  have h2 : (0:ℝ) < 2^k := by positivity
  have e : ((2:ℝ)^(-((k:ℝ)/m)))^m = 1 / 2^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]; simp
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hq (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : 1 / 2^k ≤ q^m := by rw [div_le_iff₀ h2]; linarith
  linarith

theorem sqaux (a σ R Iv Rl Il : ℝ) (ha : 0 ≤ a) (h1 : a * Rl ≤ σ * R) (h2 : a * Il ≤ σ * Iv)
    (h3 : 0 ≤ a * Rl) (h4 : 0 ≤ a * Il) : a^2*(Rl^2 + Il^2) ≤ σ^2*(R^2+Iv^2) := by
  have e1 := pow_le_pow_left₀ h3 h1 2
  have e2 := pow_le_pow_left₀ h4 h2 2
  rw [mul_pow] at e1 e2 
  rw [mul_pow] at e1 e2
  nlinarith



noncomputable def emE (a : ℝ) (s : ℂ) : ℂ :=
  emD a s - ((((a:ℝ):ℂ) ^ (-s) - (((a + 1 : ℝ)) : ℂ) ^ (-s)) / 2)

theorem cpow_one_sub_eq (y : ℝ) (hy : 0 < y) (s : ℂ) : (y:ℂ) ^ (1 - s) = (y:ℂ) * (y:ℂ) ^ (-s) := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [show 1 - s = -s + 1 by ring, Complex.cpow_add _ _ hy0, Complex.cpow_one]; ring

theorem emE_integral (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    emE a s = s * (s + 1) * ∫ u in a..(a+1), ((((u - a) * (u - a - 1) / 2 : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set P : ℝ → ℂ := fun u => ((((u - a) * (u - a - 1) / 2 : ℝ)) : ℂ) with hP
  set F : ℝ → ℂ := fun u => s * (u : ℂ) ^ (1 - s) / (1 - s) + (((a + 1/2 : ℝ)) : ℂ) * (u : ℂ) ^ (-s)
      - s * P u * (u : ℂ) ^ (-s - 1) with hF
  have hd : ∀ x ∈ Set.uIcc a (a+1), HasDerivAt F (s * (s + 1) * (P x * (x : ℂ) ^ (-s - 2))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hsl := Complex.ofReal_mem_slitPlane.2 hxp
    have d1 := (Complex.hasStrictDerivAt_cpow_const (c := 1 - s) hsl).hasDerivAt.comp_ofReal
    have d2 := (Complex.hasStrictDerivAt_cpow_const (c := -s) hsl).hasDerivAt.comp_ofReal
    have d3 := (Complex.hasStrictDerivAt_cpow_const (c := -s - 1) hsl).hasDerivAt.comp_ofReal
    have dPr : HasDerivAt (fun u : ℝ => (u - a) * (u - a - 1) / 2) (x - a - 1/2) x := by
      have := (((hasDerivAt_id' x).sub_const a).mul ((hasDerivAt_id' x).sub_const (a + 1))).div_const 2
      convert this using 1
      · funext u; simp only [Pi.mul_apply]; ring
      · ring
    have dP : HasDerivAt P (((x - a - 1/2 : ℝ)) : ℂ) x := by
      have := dPr.ofReal_comp
      simpa [hP] using this
    have := (((d1.const_mul s).div_const (1 - s)).add (d2.const_mul (((a + 1/2 : ℝ)) : ℂ))).sub
      ((dP.const_mul s).mul d3)
    convert this using 1
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hxp.ne'
    have e1 : (1 - s - 1) = -s := by ring
    have e2 : (-s - 1 - 1) = -s - 2 := by ring
    have p1 : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 2) * x * x := by
      rw [show -s = (-s - 2) + 1 + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_add _ _ hx0,
        Complex.cpow_one]; ring_nf
    have p2 : (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-s - 2) * x := by
      rw [show -s - 1 = (-s - 2) + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_one]
    rw [e1, e2, p2, p1]
    simp only [hP]
    field_simp
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => s * (s + 1) * (P x * (x : ℂ) ^ (-s - 2))) (Set.uIcc a (a+1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by simp only [hP]; fun_prop)
    exact (Complex.hasStrictDerivAt_cpow_const (c := -s - 2) (Complex.ofReal_mem_slitPlane.2 hxp)).hasDerivAt.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hI
  rw [hI]
  have hPa : P a = 0 := by simp [hP]
  have hPb : P (a + 1) = 0 := by simp [hP]
  simp only [hF, hPa, hPb, mul_zero, zero_mul, sub_zero]
  unfold emE emD
  rw [cpow_one_sub_eq a ha, cpow_one_sub_eq (a+1) (by linarith)]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  field_simp
  push_cast
  ring

theorem int_bump (a : ℝ) : ∫ x in a..(a+1), (x - a) * (a + 1 - x) / 2 = 1/12 := by
  have h := intervalIntegral.integral_comp_sub_right (fun x : ℝ => x * (1 - x) / 2) (a := a) (b := a + 1) a
  simp only [sub_self, add_sub_cancel_left] at h
  have e : (fun x : ℝ => (x - a) * (a + 1 - x) / 2) = fun x => (x - a) * (1 - (x - a)) / 2 := by
    ext x; ring
  rw [e, h]
  have e2 : (fun x : ℝ => x * (1 - x) / 2) = fun x => x / 2 - x ^ 2 / 2 := by ext x; ring
  rw [e2]
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun x : ℝ => x^2/4 - x^3/6) (x / 2 - x ^ 2 / 2) x := by
    intro x _
    have := ((hasDerivAt_pow 2 x).div_const 4).sub ((hasDerivAt_pow 3 x).div_const 6)
    convert this using 1; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun x : ℝ => x / 2 - x ^ 2 / 2)).intervalIntegrable _ _)]
  norm_num

theorem emE_bound (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emE a s‖ ≤ ‖s‖ * ‖s + 1‖ * (a ^ (-(s.re + 2)) / 12) := by
  rw [emE_integral a ha s hs, norm_mul, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => ((((u - a) * (u - a - 1) / 2 : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2))
    (g := fun u : ℝ => (u - a) * (a + 1 - u) / 2 * a ^ (-(s.re + 2))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_eq_abs]
      have : (-s - 2).re = -(s.re + 2) := by simp; ring
      rw [this]
      have h1 : u ^ (-(s.re + 2)) ≤ a ^ (-(s.re + 2)) :=
        Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)
      have hab : |(u - a) * (u - a - 1) / 2| = (u - a) * (a + 1 - u) / 2 := by
        rw [abs_of_nonpos]
        · ring
        · have h3 : 0 ≤ u - a := by linarith [hu.1]
          have h4 : u - a - 1 ≤ 0 := by linarith [hu.2]
          have := mul_nonpos_of_nonneg_of_nonpos h3 h4
          linarith
      rw [hab]
      have h2 : 0 ≤ (u - a) * (a + 1 - u) / 2 := by
        have h3 : 0 ≤ u - a := by linarith [hu.1]
        have h4 : 0 ≤ a + 1 - u := by linarith [hu.2]
        positivity
      exact mul_le_mul_of_nonneg_left h1 h2))
    ((by fun_prop : Continuous (fun u : ℝ => (u - a) * (a + 1 - u) / 2 * a ^ (-(s.re + 2)))).intervalIntegrable _ _)
  refine hle.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_mul_const, int_bump]
  ring

theorem sum_sig2 (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-(σ+2))) ∧
    ∑' k : ℕ, ((N:ℝ) + k) ^ (-(σ+2)) ≤ (N:ℝ) ^ (-(σ+2)) + (N:ℝ) ^ (-(σ+1)) / (σ+1) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ht := tele_real N hN (σ+1) (by linarith)
  have hb : ∀ k : ℕ, ((N:ℝ) + (k+1:ℕ)) ^ (-(σ+2)) ≤
      1 / (σ+1) * (((N:ℝ) + k) ^ (-(σ+1)) - ((N:ℝ) + (k+1:ℕ)) ^ (-(σ+1))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele (σ+1) (by linarith) ((N:ℝ) + k) (by linarith)
    have e1 : ((N:ℝ) + (k+1:ℕ)) = (N:ℝ) + k + 1 := by push_cast; ring
    have e2 : -(σ+1+1) = -(σ+2) := by ring
    rw [e1, one_div_mul_eq_div]; rw [e2] at this; exact this
  have hnn : ∀ k : ℕ, 0 ≤ ((N:ℝ) + (k+1:ℕ)) ^ (-(σ+2)) := fun k => by positivity
  have hs1 : Summable (fun k : ℕ => ((N:ℝ) + (k+1:ℕ)) ^ (-(σ+2))) :=
    Summable.of_nonneg_of_le hnn hb (ht.1.mul_left _)
  have hs : Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-(σ+2))) :=
    (summable_nat_add_iff 1).1 hs1
  refine ⟨hs, ?_⟩
  have hsplit := hs.sum_add_tsum_nat_add 1
  have hle := Summable.tsum_le_tsum hb hs1 (ht.1.mul_left (1 / (σ+1)))
  rw [tsum_mul_left, ht.2] at hle
  rw [← hsplit, Finset.sum_range_one]
  simp only [Nat.cast_zero, add_zero]
  have e3 : 1 / (σ + 1) * (N:ℝ) ^ (-(σ + 1)) = (N:ℝ) ^ (-(σ+1)) / (σ+1) := by ring
  rw [e3] at hle
  linarith

theorem emE_summable (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emE ((N:ℝ) + k) s) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  refine Summable.of_norm_bounded (((sum_sig2 N hN s.re hs0).1.mul_left (‖s‖ * ‖s + 1‖ / 12))) ?_
  intro k
  have := emE_bound ((N:ℝ) + k) (by positivity) s hs0 hs
  refine this.trans (le_of_eq ?_); ring

theorem cpow_tend_zero (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) :
    Filter.Tendsto (fun k : ℕ => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (-s) / 2) Filter.atTop (nhds 0) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (rpow_tend_zero N hN s.re hs0).div_const 2
  simp only [zero_div] at h
  refine h.congr (fun k => ?_)
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp

theorem emTail_eq_E (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    emTail N s = ∑' k : ℕ, emE ((N:ℝ) + k) s + ((N:ℂ)) ^ (-s) / 2 := by
  set f : ℕ → ℂ := fun k => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (-s) / 2 with hf
  have hD : ∀ k : ℕ, emD ((N:ℝ) + k) s = emE ((N:ℝ) + k) s + (f k - f (k+1)) := by
    intro k
    unfold emE
    simp only [hf]
    push_cast
    ring
  have hsD : Summable (fun k : ℕ => f k - f (k+1)) := by
    have := (emTail_summable N hN s hs0 hs).sub (emE_summable N hN s hs0 hs)
    refine this.congr (fun k => ?_)
    rw [hD k]; ring
  have htel := tele_tsum f 0 hsD (cpow_tend_zero N hN s hs0)
  unfold emTail
  rw [tsum_congr hD, (emE_summable N hN s hs0 hs).tsum_add hsD, htel]
  simp [hf]

theorem emE_tail_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖∑' k : ℕ, emE ((N:ℝ) + k) s‖ ≤
      ‖s‖ * ‖s + 1‖ / 12 * ((N:ℝ) ^ (-(s.re+2)) + (N:ℝ) ^ (-(s.re+1)) / (s.re+1)) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hS := sum_sig2 N hN s.re hs0
  have hb : ∀ k : ℕ, ‖emE ((N:ℝ) + k) s‖ ≤ ‖s‖ * ‖s + 1‖ / 12 * ((N:ℝ) + k) ^ (-(s.re+2)) := by
    intro k
    have := emE_bound ((N:ℝ) + k) (by positivity) s hs0 hs
    refine this.trans (le_of_eq ?_); ring
  have hsn : Summable (fun k : ℕ => ‖emE ((N:ℝ) + k) s‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hb (hS.1.mul_left _)
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  refine (Summable.tsum_le_tsum hb hsn (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hS.2 (by positivity)

/-- Second-order (trapezoid) Euler-Maclaurin certificate criterion. -/
theorem zeta_ne_zero_EM2 (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s‖ * ‖s + 1‖ / 12 * ((N:ℝ) ^ (-(s.re+2)) + (N:ℝ) ^ (-(s.re+1)) / (s.re+1)) <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s - (N:ℂ) ^ (-s) / 2 + (N : ℂ) ^ (1 - s) / (s - 1)‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin N hN s h0 h1
  rw [hz] at e
  have hT := emTail_eq_E N hN s h0 h1
  have hb := emE_tail_bound N hN s h0 h1
  have : ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s - (N:ℂ) ^ (-s) / 2 + (N : ℂ) ^ (1 - s) / (s - 1)
      = ∑' k : ℕ, emE ((N:ℝ) + k) s := by
    unfold emTail at hT
    linear_combination -e + hT
  rw [this] at h
  linarith


/-! Certified trig enclosures, abs-free (every side condition is a rational inequality for norm_num). -/

theorem mul_lb (x y x0 x1 y0 y1 m : ℝ) (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1)
    (h1 : m ≤ x0*y0) (h2 : m ≤ x0*y1) (h3 : m ≤ x1*y0) (h4 : m ≤ x1*y1) : m ≤ x*y := by
  rcases le_total 0 x with hx | hx
  · rcases le_total 0 y0 with hy | hy
    · nlinarith [mul_le_mul_of_nonneg_left hy0 hx, mul_le_mul_of_nonneg_right hx0 hy]
    · nlinarith [mul_le_mul_of_nonneg_left hy0 hx, mul_le_mul_of_nonpos_right hx1 hy]
  · rcases le_total 0 y1 with hy | hy
    · nlinarith [mul_le_mul_of_nonpos_left hy1 hx, mul_le_mul_of_nonneg_right hx0 hy]
    · nlinarith [mul_le_mul_of_nonpos_left hy1 hx, mul_le_mul_of_nonpos_right hx1 hy]

theorem mul_ub (x y x0 x1 y0 y1 m : ℝ) (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1)
    (h1 : x0*y0 ≤ m) (h2 : x0*y1 ≤ m) (h3 : x1*y0 ≤ m) (h4 : x1*y1 ≤ m) : x*y ≤ m := by
  have := mul_lb (-x) y (-x1) (-x0) y0 y1 (-m) (by linarith) (by linarith) hy0 hy1
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  nlinarith

theorem trig_base (y clo chi slo shi : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (h1 : clo ≤ 1 - y^2/2 - y^4*(5/96)) (h2 : 1 - y^2/2 + y^4*(5/96) ≤ chi)
    (h3 : slo ≤ y - y^3/6 - y^4*(5/96)) (h4 : y - y^3/6 + y^4*(5/96) ≤ shi) :
    (clo ≤ Real.cos y ∧ Real.cos y ≤ chi) ∧ (slo ≤ Real.sin y ∧ Real.sin y ≤ shi) := by
  have hy : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; exact hy1
  have hc := abs_le.1 (Real.cos_bound hy)
  have hs := abs_le.1 (Real.sin_bound hy)
  rw [abs_of_nonneg hy0] at hc hs
  exact ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

theorem trig_dbl (y c0 c1 s0 s1 Q0 Q1 c0' c1' s0' s1' : ℝ)
    (hc : c0 ≤ Real.cos y ∧ Real.cos y ≤ c1) (hs : s0 ≤ Real.sin y ∧ Real.sin y ≤ s1)
    (hQ0 : Q0 ≤ c0*c0 ∧ Q0 ≤ c0*c1 ∧ Q0 ≤ c1*c1 ∨ Q0 ≤ 0)
    (hQa : c0*c0 ≤ Q1) (hQb : c1*c1 ≤ Q1)
    (hc0 : c0' ≤ 2*Q0 - 1) (hc1 : 2*Q1 - 1 ≤ c1')
    (hm1 : s0' ≤ 2*(s0*c0)) (hm2 : s0' ≤ 2*(s0*c1)) (hm3 : s0' ≤ 2*(s1*c0)) (hm4 : s0' ≤ 2*(s1*c1))
    (hn1 : 2*(s0*c0) ≤ s1') (hn2 : 2*(s0*c1) ≤ s1') (hn3 : 2*(s1*c0) ≤ s1') (hn4 : 2*(s1*c1) ≤ s1') :
    (c0' ≤ Real.cos (2*y) ∧ Real.cos (2*y) ≤ c1') ∧ (s0' ≤ Real.sin (2*y) ∧ Real.sin (2*y) ≤ s1') := by
  set c := Real.cos y
  set s := Real.sin y
  have hcc_lo : Q0 ≤ c*c := by
    rcases hQ0 with ⟨h1, h2, h3⟩ | h
    · exact mul_lb c c c0 c1 c0 c1 Q0 hc.1 hc.2 hc.1 hc.2 h1 h2 (by linarith [mul_comm c0 c1]) h3
    · nlinarith [mul_self_nonneg c]
  have hcc_hi : c*c ≤ Q1 := by
    rcases le_total 0 c with h | h
    · rcases le_total 0 c0 with h' | h'
      · nlinarith [hc.1, hc.2]
      · nlinarith [hc.1, hc.2]
    · nlinarith [hc.1, hc.2]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Real.cos_two_mul]; nlinarith
  · rw [Real.cos_two_mul]; nlinarith
  · rw [Real.sin_two_mul]
    have := mul_lb s c s0 s1 c0 c1 (s0'/2) hs.1 hs.2 hc.1 hc.2 (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · rw [Real.sin_two_mul]
    have := mul_ub s c s0 s1 c0 c1 (s1'/2) hs.1 hs.2 hc.1 hc.2 (by linarith) (by linarith) (by linarith) (by linarith)
    linarith

/-- Lipschitz widening: an enclosure at x0 gives one at any x with |x - x0| ≤ δ. -/
theorem trig_shift (x x0 c0 c1 s0 s1 δ : ℝ)
    (hc : c0 ≤ Real.cos x0 ∧ Real.cos x0 ≤ c1) (hs : s0 ≤ Real.sin x0 ∧ Real.sin x0 ≤ s1)
    (hx1 : x0 - δ ≤ x) (hx2 : x ≤ x0 + δ) :
    (c0 - δ ≤ Real.cos x ∧ Real.cos x ≤ c1 + δ) ∧ (s0 - δ ≤ Real.sin x ∧ Real.sin x ≤ s1 + δ) := by
  have hd : |x - x0| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
  have h1 := abs_le.1 ((Real.abs_cos_sub_cos_le x x0).trans hd)
  have h2 := abs_le.1 ((Real.abs_sin_sub_sin_le x x0).trans hd)
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

/-- linear lower bound of r * X from a lower bound X0 of X and r ∈ [r0,r1], r0 > 0. -/
theorem scal_lb (r X r0 r1 X0 m : ℝ) (hr : r0 ≤ r ∧ r ≤ r1) (hr0 : 0 < r0) (hX : X0 ≤ X)
    (h1 : m ≤ r0*X0) (h2 : m ≤ r1*X0) : m ≤ r*X := by
  rcases le_total 0 X0 with h | h
  · nlinarith [mul_le_mul_of_nonneg_right hr.1 h, mul_le_mul_of_nonneg_left hX (le_trans hr0.le hr.1)]
  · nlinarith [mul_le_mul_of_nonpos_right hr.2 h, mul_le_mul_of_nonneg_left hX (le_trans hr0.le hr.1)]



/-! General-N projection certificate for the second-order Euler-Maclaurin criterion. -/

theorem cpow_nat_neg (n : ℕ) (hn : 0 < n) (s : ℂ) :
    ((n:ℂ))^(-s) = ⟨(n:ℝ)^(-s.re)*Real.cos (s.im*Real.log n), -((n:ℝ)^(-s.re)*Real.sin (s.im*Real.log n))⟩ := by
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero hn0]
  have hre : (Complex.log (n:ℂ)).re = Real.log n := by
    rw [Complex.log_re]; simp
  have him : (Complex.log (n:ℂ)).im = 0 := by
    rw [Complex.log_im]
    have := Complex.arg_ofReal_of_nonneg (x := (n:ℝ)) hnr.le
    simpa using this
  rw [Real.rpow_def_of_pos hnr]
  apply Complex.ext
  · simp [Complex.exp_re, hre, him, mul_comm]
  · simp [Complex.exp_im, hre, him, mul_comm]

/-- projection of z * n^(-s) onto (α, β). -/
noncomputable def tproj (α β : ℝ) (n : ℕ) (u v σ τ : ℝ) : ℝ :=
  (n:ℝ)^(-σ) * (Real.cos (τ*Real.log n) * (α*u + β*v) + Real.sin (τ*Real.log n) * (α*v - β*u))

theorem tproj_eq (α β : ℝ) (n : ℕ) (hn : 0 < n) (z s : ℂ) :
    α * (z * ((n:ℂ))^(-s)).re + β * (z * ((n:ℂ))^(-s)).im = tproj α β n z.re z.im s.re s.im := by
  rw [cpow_nat_neg n hn s]
  simp only [Complex.mul_re, Complex.mul_im]
  unfold tproj
  ring

/-- Main sum times (s - 1), split as N-1 plain terms plus the corrected last term. -/
theorem mainQ_eq (M : ℕ) (s : ℂ) (h1 : s ≠ 1) :
    (s - 1) * (∑ n ∈ Finset.range (M+1), 1 / ((n : ℂ) + 1) ^ s - (((M+1:ℕ)):ℂ) ^ (-s) / 2
        + (((M+1:ℕ)) : ℂ) ^ (1 - s) / (s - 1))
      = ∑ n ∈ Finset.range M, (s - 1) * (((n+1:ℕ)):ℂ)^(-s)
        + ((s - 1)/2 + ((M+1:ℕ):ℂ)) * (((M+1:ℕ)):ℂ)^(-s) := by
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hM0 : (((M+1:ℕ)):ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero M)
  have e1 : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ s = (((n+1:ℕ)):ℂ)^(-s) := by
    intro n; rw [Complex.cpow_neg, one_div]; push_cast; ring_nf
  have e2 : (((M+1:ℕ)) : ℂ) ^ (1 - s) = ((M+1:ℕ):ℂ) * (((M+1:ℕ)):ℂ)^(-s) := by
    rw [show 1 - s = -s + 1 by ring, Complex.cpow_add _ _ hM0, Complex.cpow_one]; ring
  simp only [e1, e2]
  rw [Finset.sum_range_succ, ← Finset.mul_sum]
  generalize (∑ x ∈ Finset.range M, (((x+1:ℕ)):ℂ) ^ (-s)) = S
  generalize (((M+1:ℕ)):ℂ) ^ (-s) = P
  field_simp
  ring

theorem norm_ge_of_proj (z : ℂ) (α β ℓ : ℝ) (hab : α^2 + β^2 ≤ 1) (hl : 0 ≤ ℓ)
    (h : ℓ ≤ α * z.re + β * z.im) : ℓ ≤ ‖z‖ := by
  have h1 : (α*z.re + β*z.im)^2 ≤ (α^2+β^2)*(z.re^2+z.im^2) := by nlinarith [sq_nonneg (α*z.im - β*z.re)]
  have h2 : (α^2+β^2)*(z.re^2+z.im^2) ≤ z.re^2 + z.im^2 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have h3 : ℓ^2 ≤ (α*z.re + β*z.im)^2 := pow_le_pow_left₀ hl h 2
  have h4 : ‖z‖^2 = z.re^2 + z.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have : ℓ^2 ≤ ‖z‖^2 := by linarith
  exact (pow_le_pow_iff_left₀ hl (norm_nonneg _) (by norm_num)).1 this

/-- THE general certificate: a projection floor of (s-1)·main beating the second-order tail. -/
theorem zeta_ne_zero_projN (M : ℕ) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) (α β ℓ : ℝ)
    (hab : α^2 + β^2 ≤ 1) (hl : 0 ≤ ℓ)
    (hproj : ℓ ≤ ∑ n ∈ Finset.range M, tproj α β (n+1) (s.re - 1) s.im s.re s.im
        + tproj α β (M+1) ((s.re - 1)/2 + (M+1:ℕ)) (s.im/2) s.re s.im)
    (hK : (s.re^2+s.im^2)*((s.re+1)^2+s.im^2)*((s.re-1)^2+s.im^2)
        * (((M+1:ℕ):ℝ) ^ (-(s.re+2)) + ((M+1:ℕ):ℝ) ^ (-(s.re+1)) / (s.re+1))^2 < 144 * ℓ^2) :
    riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_EM2 (M+1) (by omega) s h0 h1
  set Mn := ∑ n ∈ Finset.range (M+1), 1 / ((n : ℂ) + 1) ^ s - (((M+1:ℕ)):ℂ) ^ (-s) / 2
        + (((M+1:ℕ)) : ℂ) ^ (1 - s) / (s - 1) with hMn
  have hQ := mainQ_eq M s h1
  rw [← hMn] at hQ
  have hpr : ℓ ≤ α * ((s - 1) * Mn).re + β * ((s - 1) * Mn).im := by
    rw [hQ]
    simp only [Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum]
    have ht : ∀ n ∈ Finset.range M, α * ((s - 1) * (((n+1:ℕ)):ℂ)^(-s)).re + β * ((s - 1) * (((n+1:ℕ)):ℂ)^(-s)).im
        = tproj α β (n+1) (s.re - 1) s.im s.re s.im := by
      intro n _
      rw [tproj_eq α β (n+1) (Nat.succ_pos n) (s - 1) s]; simp
    have hl2 := tproj_eq α β (M+1) (Nat.succ_pos M) ((s - 1)/2 + ((M+1:ℕ):ℂ)) s
    have e3 : ((s - 1)/2 + ((M+1:ℕ):ℂ)).re = (s.re - 1)/2 + (M+1:ℕ) := by simp
    have e4 : ((s - 1)/2 + ((M+1:ℕ):ℂ)).im = s.im/2 := by simp
    rw [e3, e4] at hl2
    have hs : α * ∑ n ∈ Finset.range M, ((s - 1) * (((n+1:ℕ)):ℂ)^(-s)).re
        + β * ∑ n ∈ Finset.range M, ((s - 1) * (((n+1:ℕ)):ℂ)^(-s)).im
        = ∑ n ∈ Finset.range M, tproj α β (n+1) (s.re - 1) s.im s.re s.im := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl ht
    nlinarith [hs, hl2, hproj]
  have hn := norm_ge_of_proj _ α β ℓ hab hl hpr
  rw [norm_mul] at hn
  have hu : 0 < ‖s - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  set B := ((M+1:ℕ):ℝ) ^ (-(s.re+2)) + ((M+1:ℕ):ℝ) ^ (-(s.re+1)) / (s.re+1) with hB
  have hB0 : 0 ≤ B := by positivity
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hp2 : ‖s + 1‖^2 = (s.re+1)^2 + s.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hA : 0 ≤ ‖s‖ * ‖s + 1‖ * ‖s - 1‖ * B := by positivity
  have hsq : (‖s‖ * ‖s + 1‖ * ‖s - 1‖ * B)^2 < (12*ℓ)^2 := by
    rw [mul_pow, mul_pow, mul_pow, hs2, hp2, hu2]; nlinarith [hK]
  have hlt : ‖s‖ * ‖s + 1‖ * ‖s - 1‖ * B < 12*ℓ := by
    exact (pow_lt_pow_iff_left₀ hA (by positivity) (by norm_num)).1 hsq
  -- ‖s‖‖s+1‖/12 B < ‖Mn‖  ⇐  ‖s‖‖s+1‖‖s-1‖B < 12 ℓ ≤ 12 ‖s-1‖ ‖Mn‖
  have : ‖s‖ * ‖s + 1‖ * B * ‖s - 1‖ < 12 * (‖s - 1‖ * ‖Mn‖) := by nlinarith
  have h12 : ‖s‖ * ‖s + 1‖ / 12 * B * ‖s - 1‖ < ‖Mn‖ * ‖s - 1‖ := by nlinarith
  exact lt_of_mul_lt_mul_right h12 hu.le

/-- Generic per-term box floor: m ≤ tproj given enclosures. -/
theorem tproj_lb (α β : ℝ) (n : ℕ) (u v σ τ ρ0 ρ1 C0 C1 S0 S1 A0 A1 B0 B1 Pc Ps m : ℝ)
    (hρ : ρ0 ≤ (n:ℝ)^(-σ) ∧ (n:ℝ)^(-σ) ≤ ρ1) (hρ0 : 0 < ρ0)
    (hc : C0 ≤ Real.cos (τ*Real.log n) ∧ Real.cos (τ*Real.log n) ≤ C1)
    (hs : S0 ≤ Real.sin (τ*Real.log n) ∧ Real.sin (τ*Real.log n) ≤ S1)
    (hA : A0 ≤ α*u + β*v ∧ α*u + β*v ≤ A1) (hB : B0 ≤ α*v - β*u ∧ α*v - β*u ≤ B1)
    (h1 : Pc ≤ C0*A0) (h2 : Pc ≤ C0*A1) (h3 : Pc ≤ C1*A0) (h4 : Pc ≤ C1*A1)
    (h5 : Ps ≤ S0*B0) (h6 : Ps ≤ S0*B1) (h7 : Ps ≤ S1*B0) (h8 : Ps ≤ S1*B1)
    (hm1 : m ≤ ρ0*(Pc+Ps)) (hm2 : m ≤ ρ1*(Pc+Ps)) : m ≤ tproj α β n u v σ τ := by
  unfold tproj
  have a := mul_lb _ _ C0 C1 A0 A1 Pc hc.1 hc.2 hA.1 hA.2 h1 h2 h3 h4
  have b := mul_lb _ _ S0 S1 B0 B1 Ps hs.1 hs.2 hB.1 hB.2 h5 h6 h7 h8
  exact scal_lb _ _ ρ0 ρ1 (Pc+Ps) m hρ hρ0 (by linarith) hm1 hm2


theorem nat_rpow_lo (n : ℕ) (hn : 0 < n) (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : q^m * (n:ℝ)^k ≤ 1) :
    q ≤ (n:ℝ)^(-((k:ℝ)/m)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < (n:ℝ)^k := by positivity
  have e : ((n:ℝ)^(-((k:ℝ)/m)))^m = 1 / (n:ℝ)^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg hn'.le, Real.rpow_natCast]; simp
  have hp : 0 ≤ (n:ℝ)^(-((k:ℝ)/m)) := by positivity
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hp (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : q^m ≤ 1 / (n:ℝ)^k := by rw [le_div_iff₀ h2]; exact h
  linarith

theorem nat_rpow_hi (n : ℕ) (hn : 0 < n) (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : 1 ≤ q^m * (n:ℝ)^k) :
    (n:ℝ)^(-((k:ℝ)/m)) ≤ q := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < (n:ℝ)^k := by positivity
  have e : ((n:ℝ)^(-((k:ℝ)/m)))^m = 1 / (n:ℝ)^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg hn'.le, Real.rpow_natCast]; simp
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hq (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : 1 / (n:ℝ)^k ≤ q^m := by rw [div_le_iff₀ h2]; linarith
  linarith

theorem rpowN_encl (n : ℕ) (hn : 1 ≤ n) (σ : ℝ) (ka kb : ℕ) (r0 r1 : ℝ) (hr0 : 0 < r0) (hr1 : 0 < r1)
    (hr0' : r0^64 * (n:ℝ)^kb ≤ 1) (hr1' : 1 ≤ r1^64 * (n:ℝ)^ka)
    (h1 : (ka:ℝ)/64 ≤ σ) (h2 : σ ≤ (kb:ℝ)/64) : r0 ≤ (n:ℝ)^(-σ) ∧ (n:ℝ)^(-σ) ≤ r1 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlo := nat_rpow_lo n (by omega) r0 kb 64 hr0.le (by norm_num) hr0'
  have hhi := nat_rpow_hi n (by omega) r1 ka 64 hr1.le (by norm_num) hr1'
  push_cast at hlo hhi
  constructor
  · exact le_trans hlo (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  · exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hhi

theorem phase_boundN (n : ℕ) (L0 L1 : ℝ) (hL : L0 < Real.log (n:ℝ) ∧ Real.log (n:ℝ) < L1)
    (τ t0 t1 xc δ : ℝ) (h3 : t0 ≤ τ) (h4 : τ ≤ t1) (ht0 : 0 ≤ t0)
    (hlo : xc - δ ≤ t0 * L0) (hhi : t1 * L1 ≤ xc + δ) (hL0 : 0 ≤ L0) :
    xc - δ ≤ τ * Real.log (n:ℝ) ∧ τ * Real.log (n:ℝ) ≤ xc + δ := by
  have hτ : 0 ≤ τ := le_trans ht0 h3
  constructor
  · nlinarith [hL.1]
  · nlinarith [hL.2]

theorem tproj_one (α β u v σ τ : ℝ) : tproj α β 1 u v σ τ = α*u + β*v := by
  simp [tproj]

theorem rpow_shift (n : ℕ) (hn : 0 < n) (σ : ℝ) (k : ℕ) :
    (n:ℝ)^(-(σ + k)) = (n:ℝ)^(-σ) / (n:ℝ)^k := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [show -(σ + k) = -σ + (-(k:ℝ)) by ring, Real.rpow_add hn', Real.rpow_neg hn'.le (k:ℝ), Real.rpow_natCast]
  ring

/-- Box bound for the second-order tail side. -/
theorem K_box (N : ℕ) (hN : 0 < N) (σ τ a b t1 ρ1 ℓ : ℝ) (ha : 0 < a) (h1 : a ≤ σ) (h2 : σ ≤ b) (hb : b ≤ 1)
    (h3 : 0 ≤ τ) (h4 : τ ≤ t1) (hρ : (N:ℝ)^(-σ) ≤ ρ1)
    (hfin : (b^2+t1^2)*((b+1)^2+t1^2)*((1-a)^2+t1^2)*(ρ1/(N:ℝ)^2 + ρ1/((N:ℝ)*(a+1)))^2 < 144*ℓ^2) :
    (σ^2+τ^2)*((σ+1)^2+τ^2)*((σ-1)^2+τ^2)
      * ((N:ℝ) ^ (-(σ+2)) + (N:ℝ) ^ (-(σ+1)) / (σ+1))^2 < 144 * ℓ^2 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have e2 := rpow_shift N hN σ 2
  have e1 := rpow_shift N hN σ 1
  push_cast at e1 e2
  rw [e1, e2]
  set ρ := (N:ℝ)^(-σ)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : 0 ≤ ρ1 := le_trans hρ0.le hρ
  have hσ1 : 0 < σ + 1 := by linarith
  have ha1 : 0 < a + 1 := by linarith
  have hB : ρ/(N:ℝ)^2 + ρ/(N:ℝ)^1/(σ+1) ≤ ρ1/(N:ℝ)^2 + ρ1/((N:ℝ)*(a+1)) := by
    have i1 : ρ/(N:ℝ)^2 ≤ ρ1/(N:ℝ)^2 := div_le_div_of_nonneg_right hρ (by positivity)
    have i2 : ρ/(N:ℝ)^1/(σ+1) ≤ ρ1/((N:ℝ)*(a+1)) := by
      rw [pow_one, div_div]
      exact div_le_div₀ hρ1 hρ (by positivity) (by nlinarith)
    linarith
  have hB0 : 0 ≤ ρ/(N:ℝ)^2 + ρ/(N:ℝ)^1/(σ+1) :=
    add_nonneg (div_nonneg hρ0.le (by positivity)) (div_nonneg (div_nonneg hρ0.le (by positivity)) hσ1.le)
  have hB2 := pow_le_pow_left₀ hB0 hB 2
  have s1 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
  have s2 : τ^2 ≤ t1^2 := pow_le_pow_left₀ h3 h4 2
  have s3 : (σ+1)^2 ≤ (b+1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have s4 : (1-σ)^2 ≤ (1-a)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e3 : (σ-1)^2+τ^2 ≤ (1-a)^2+t1^2 := by
    have : (σ-1)^2 = (1-σ)^2 := by ring
    linarith
  have hL : (σ^2+τ^2)*((σ+1)^2+τ^2)*((σ-1)^2+τ^2) ≤ (b^2+t1^2)*((b+1)^2+t1^2)*((1-a)^2+t1^2) := by
    apply mul_le_mul _ e3 (by positivity) (by positivity)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hP : 0 ≤ (b^2+t1^2)*((b+1)^2+t1^2)*((1-a)^2+t1^2) := by positivity
  have := mul_le_mul hL hB2 (sq_nonneg _) hP
  linarith

theorem log4_encl : (13862943606/10000000000 : ℝ) < Real.log ((4:ℕ):ℝ) ∧ Real.log ((4:ℕ):ℝ) < 13862943616/10000000000 := by
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  have e : Real.log ((4:ℕ):ℝ) = 2 * Real.log 2 := by
    rw [show ((4:ℕ):ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring
  rw [e]; constructor <;> linarith

theorem log6_encl : (17917594686/10000000000 : ℝ) < Real.log ((6:ℕ):ℝ) ∧ Real.log ((6:ℕ):ℝ) < 17917594698/10000000000 := by
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  have l3 := RCL.log3_encl
  have e : Real.log ((6:ℕ):ℝ) = Real.log 2 + Real.log 3 := by
    rw [show ((6:ℕ):ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [e]; constructor <;> linarith [l3.1, l3.2]

theorem log2_encl : (6931471803/10000000000 : ℝ) < Real.log ((2:ℕ):ℝ) ∧ Real.log ((2:ℕ):ℝ) < 6931471808/10000000000 := by
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  push_cast; constructor <;> linarith

theorem log3n_encl : (10986122883/10000000000 : ℝ) < Real.log ((3:ℕ):ℝ) ∧ Real.log ((3:ℕ):ℝ) < 10986122890/10000000000 := by
  push_cast; exact RCL.log3_encl

theorem log5n_encl : (16094379118/10000000000 : ℝ) < Real.log ((5:ℕ):ℝ) ∧ Real.log ((5:ℕ):ℝ) < 16094379131/10000000000 := by
  push_cast; exact RCL.log5_encl


/-! Fourth-order Euler-Maclaurin (B2 correction term; sign-definite kernel x²(1-x)²/24). -/

noncomputable def emF (a : ℝ) (s : ℂ) : ℂ :=
  emE a s + s * ((((a:ℝ):ℂ)) ^ (-s - 1) - (((a + 1 : ℝ)) : ℂ) ^ (-s - 1)) / 12

set_option maxHeartbeats 1000000 in
theorem emF_integral (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    emF a s = s * (s + 1) * (s + 2) * (s + 3) *
      ∫ u in a..(a+1), ((((u - a)^2 * (u - a - 1)^2 / 24 : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 4) := by
  set P : ℝ → ℂ := fun u => ((((u - a) * (u - a - 1) / 2 : ℝ)) : ℂ) with hP
  set R1 : ℝ → ℂ := fun u => ((((u - a) * (u - a - 1) * (2 * (u - a) - 1) / 12 : ℝ)) : ℂ) with hR1
  set R2 : ℝ → ℂ := fun u => ((((u - a)^2 * (u - a - 1)^2 / 24 : ℝ)) : ℂ) with hR2
  set Ψ : ℝ → ℂ := fun u => -(s * (s + 1)) * (R1 u * (u : ℂ) ^ (-s - 2) + (s + 2) * R2 u * (u : ℂ) ^ (-s - 3))
      - s / 12 * (u : ℂ) ^ (-s - 1) with hΨ
  have hd : ∀ x ∈ Set.uIcc a (a+1), HasDerivAt Ψ
      (s * (s + 1) * (s + 2) * (s + 3) * (R2 x * (x : ℂ) ^ (-s - 4)) - s * (s + 1) * (P x * (x : ℂ) ^ (-s - 2))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hsl := Complex.ofReal_mem_slitPlane.2 hxp
    have d1 := (Complex.hasStrictDerivAt_cpow_const (c := -s - 2) hsl).hasDerivAt.comp_ofReal
    have d2 := (Complex.hasStrictDerivAt_cpow_const (c := -s - 3) hsl).hasDerivAt.comp_ofReal
    have d3 := (Complex.hasStrictDerivAt_cpow_const (c := -s - 1) hsl).hasDerivAt.comp_ofReal
    have e1 : HasDerivAt (fun u : ℝ => (u - a) * (u - a - 1) * (2 * (u - a) - 1) / 12)
        ((x - a) * (x - a - 1) / 2 + 1/12) x := by
      have h := ((((hasDerivAt_id' x).sub_const a).mul ((hasDerivAt_id' x).sub_const (a + 1))).mul
        ((((hasDerivAt_id' x).sub_const a).const_mul 2).sub_const 1)).div_const 12
      convert h using 1
      · funext u; (try simp only [Pi.mul_apply, Pi.pow_apply]); beta_reduce; ring
      · (try simp only [Pi.mul_apply, Pi.pow_apply]); beta_reduce; ring
    have e2 : HasDerivAt (fun u : ℝ => (u - a)^2 * (u - a - 1)^2 / 24)
        ((x - a) * (x - a - 1) * (2 * (x - a) - 1) / 12) x := by
      have h := ((((hasDerivAt_id' x).sub_const a).pow 2).mul (((hasDerivAt_id' x).sub_const (a + 1)).pow 2)).div_const 24
      convert h using 1
      · funext u; (try simp only [Pi.mul_apply, Pi.pow_apply]); beta_reduce; ring
      · (try simp only [Pi.mul_apply, Pi.pow_apply]); beta_reduce; push_cast; ring
    have dR1 : HasDerivAt R1 (((((x - a) * (x - a - 1) / 2 + 1/12 : ℝ)) : ℂ)) x := by
      simpa [hR1] using e1.ofReal_comp
    have dR2 : HasDerivAt R2 (((((x - a) * (x - a - 1) * (2 * (x - a) - 1) / 12 : ℝ)) : ℂ)) x := by
      simpa [hR2] using e2.ofReal_comp
    have := (((dR1.mul d1).add ((dR2.const_mul (s + 2)).mul d2)).const_mul (-(s * (s + 1)))).sub (d3.const_mul (s / 12))
    convert this using 1
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hxp.ne'
    have q1 : (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-s - 4) * x * x * x := by
      rw [show -s - 1 = (-s - 4) + 1 + 1 + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_add _ _ hx0,
        Complex.cpow_add _ _ hx0, Complex.cpow_one]
    have q2 : (x : ℂ) ^ (-s - 2) = (x : ℂ) ^ (-s - 4) * x * x := by
      rw [show -s - 2 = (-s - 4) + 1 + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_add _ _ hx0,
        Complex.cpow_one]
    have q3 : (x : ℂ) ^ (-s - 3) = (x : ℂ) ^ (-s - 4) * x := by
      rw [show -s - 3 = (-s - 4) + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_one]
    have r1 : (-s - 2 - 1) = -s - 3 := by ring
    have r2 : (-s - 3 - 1) = -s - 4 := by ring
    have r3 : (-s - 1 - 1) = -s - 2 := by ring
    simp only [r1, r2, r3]
    simp only [q1, q2, q3]
    simp only [hP, hR1, hR2]
    push_cast
    ring
  have cpc : ∀ c : ℂ, ContinuousOn (fun x : ℝ => (x : ℂ) ^ c) (Set.uIcc a (a+1)) := by
    intro c x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    exact ((Complex.hasStrictDerivAt_cpow_const (c := c) (Complex.ofReal_mem_slitPlane.2 hxp)).hasDerivAt.continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have cR2 : ContinuousOn (fun x : ℝ => R2 x * (x : ℂ) ^ (-s - 4)) (Set.uIcc a (a+1)) :=
    ((by simp only [hR2]; fun_prop : Continuous R2).continuousOn).mul (cpc _)
  have cP : ContinuousOn (fun x : ℝ => P x * (x : ℂ) ^ (-s - 2)) (Set.uIcc a (a+1)) :=
    ((by simp only [hP]; fun_prop : Continuous P).continuousOn).mul (cpc _)
  have i1 : IntervalIntegrable (fun x : ℝ => s * (s + 1) * (s + 2) * (s + 3) * (R2 x * (x : ℂ) ^ (-s - 4)))
      MeasureTheory.volume a (a+1) :=
    (cR2.intervalIntegrable (μ := MeasureTheory.volume)).const_mul _
  have i2 : IntervalIntegrable (fun x : ℝ => s * (s + 1) * (P x * (x : ℂ) ^ (-s - 2)))
      MeasureTheory.volume a (a+1) :=
    (cP.intervalIntegrable (μ := MeasureTheory.volume)).const_mul _
  have hI : ∫ x in a..(a+1), (s * (s + 1) * (s + 2) * (s + 3) * (R2 x * (x : ℂ) ^ (-s - 4))
      - s * (s + 1) * (P x * (x : ℂ) ^ (-s - 2))) = Ψ (a + 1) - Ψ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hI
  have hE := emE_integral a ha s hs
  have hR1a : R1 a = 0 := by simp [hR1]
  have hR1b : R1 (a + 1) = 0 := by simp [hR1]
  have hR2a : R2 a = 0 := by simp [hR2]
  have hR2b : R2 (a + 1) = 0 := by simp [hR2]
  have hΨ1 : Ψ (a + 1) = -(s / 12 * (((a + 1 : ℝ) : ℂ)) ^ (-s - 1)) := by
    simp only [hΨ, hR1b, hR2b]; push_cast; ring
  have hΨ0 : Ψ a = -(s / 12 * ((a : ℝ) : ℂ) ^ (-s - 1)) := by
    simp only [hΨ, hR1a, hR2a]; ring
  rw [hΨ1, hΨ0] at hI
  unfold emF
  rw [hE]
  simp only [hP, hR2] at hI ⊢
  linear_combination -hI

theorem int_bump4 (a : ℝ) : ∫ x in a..(a+1), (x - a)^2 * (x - a - 1)^2 / 24 = 1/720 := by
  have h := intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^2 * (x - 1)^2 / 24) (a := a) (b := a + 1) a
  simp only [sub_self, add_sub_cancel_left] at h
  have e : (fun x : ℝ => (x - a)^2 * (x - a - 1)^2 / 24) = fun x => (x - a)^2 * ((x - a) - 1)^2 / 24 := by
    ext x; ring
  rw [e, h]
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun x : ℝ => x^5/120 - x^4/48 + x^3/72) (x^2 * (x - 1)^2 / 24) x := by
    intro x _
    have := (((hasDerivAt_pow 5 x).div_const 120).sub ((hasDerivAt_pow 4 x).div_const 48)).add ((hasDerivAt_pow 3 x).div_const 72)
    convert this using 1; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun x : ℝ => x^2 * (x - 1)^2 / 24)).intervalIntegrable _ _)]
  norm_num

theorem emF_bound (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emF a s‖ ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * (a ^ (-(s.re + 4)) / 720) := by
  rw [emF_integral a ha s hs, norm_mul, norm_mul, norm_mul, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => ((((u - a)^2 * (u - a - 1)^2 / 24 : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 4))
    (g := fun u : ℝ => (u - a)^2 * (u - a - 1)^2 / 24 * a ^ (-(s.re + 4))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real, Real.norm_eq_abs]
      have : (-s - 4).re = -(s.re + 4) := by simp; ring
      rw [this]
      have h1 : u ^ (-(s.re + 4)) ≤ a ^ (-(s.re + 4)) :=
        Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)
      have h2 : 0 ≤ (u - a)^2 * (u - a - 1)^2 / 24 := by positivity
      rw [abs_of_nonneg h2]
      exact mul_le_mul_of_nonneg_left h1 h2))
    ((by fun_prop : Continuous (fun u : ℝ => (u - a)^2 * (u - a - 1)^2 / 24 * a ^ (-(s.re + 4)))).intervalIntegrable _ _)
  refine hle.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_mul_const, int_bump4]
  ring

theorem sum_sigc (N : ℕ) (hN : 1 ≤ N) (c : ℝ) (hc : 0 < c) :
    Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-(c+1))) ∧
    ∑' k : ℕ, ((N:ℝ) + k) ^ (-(c+1)) ≤ (N:ℝ) ^ (-(c+1)) + (N:ℝ) ^ (-(c)) / (c) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ht := tele_real N hN (c) (by linarith)
  have hb : ∀ k : ℕ, ((N:ℝ) + (k+1:ℕ)) ^ (-(c+1)) ≤
      1 / (c) * (((N:ℝ) + k) ^ (-(c)) - ((N:ℝ) + (k+1:ℕ)) ^ (-(c))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele (c) (by linarith) ((N:ℝ) + k) (by linarith)
    have e1 : ((N:ℝ) + (k+1:ℕ)) = (N:ℝ) + k + 1 := by push_cast; ring
    rw [e1, one_div_mul_eq_div]; exact this
  have hnn : ∀ k : ℕ, 0 ≤ ((N:ℝ) + (k+1:ℕ)) ^ (-(c+1)) := fun k => by positivity
  have hs1 : Summable (fun k : ℕ => ((N:ℝ) + (k+1:ℕ)) ^ (-(c+1))) :=
    Summable.of_nonneg_of_le hnn hb (ht.1.mul_left _)
  have hs : Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-(c+1))) :=
    (summable_nat_add_iff 1).1 hs1
  refine ⟨hs, ?_⟩
  have hsplit := hs.sum_add_tsum_nat_add 1
  have hle := Summable.tsum_le_tsum hb hs1 (ht.1.mul_left (1 / (c)))
  rw [tsum_mul_left, ht.2] at hle
  rw [← hsplit, Finset.sum_range_one]
  simp only [Nat.cast_zero, add_zero]
  have e3 : 1 / (c) * (N:ℝ) ^ (-(c)) = (N:ℝ) ^ (-(c)) / (c) := by ring
  rw [e3] at hle
  linarith



theorem emF_summable (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emF ((N:ℝ) + k) s) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  refine Summable.of_norm_bounded (((sum_sigc N hN (s.re + 3) (by linarith)).1.mul_left
    (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 720))) ?_
  intro k
  have := emF_bound ((N:ℝ) + k) (by positivity) s hs0 hs
  refine this.trans (le_of_eq ?_)
  rw [show -(s.re + 4) = -(s.re + 3 + 1) by ring]; ring

theorem cpow_tend_zero1 (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) :
    Filter.Tendsto (fun k : ℕ => -(s * ((((N:ℝ) + k : ℝ)) : ℂ) ^ (-s - 1) / 12)) Filter.atTop (nhds 0) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := ((rpow_tend_zero N hN (s.re + 1) (by linarith)).const_mul (‖s‖ / 12))
  simp only [mul_zero] at h
  refine h.congr (fun k => ?_)
  rw [norm_neg, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have : (-s - 1).re = -(s.re + 1) := by simp; ring
  rw [this]; simp; ring

theorem emTail_eq_F (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    emTail N s = ∑' k : ℕ, emF ((N:ℝ) + k) s + ((N:ℂ)) ^ (-s) / 2 - s * ((N:ℂ)) ^ (-s - 1) / 12 := by
  rw [emTail_eq_E N hN s hs0 hs]
  set g : ℕ → ℂ := fun k => -(s * ((((N:ℝ) + k : ℝ)) : ℂ) ^ (-s - 1) / 12) with hg
  have hD : ∀ k : ℕ, emE ((N:ℝ) + k) s = emF ((N:ℝ) + k) s + (g k - g (k+1)) := by
    intro k
    unfold emF
    simp only [hg]
    push_cast
    ring
  have hsD : Summable (fun k : ℕ => g k - g (k+1)) := by
    have := (emE_summable N hN s hs0 hs).sub (emF_summable N hN s hs0 hs)
    refine this.congr (fun k => ?_)
    rw [hD k]; ring
  have htel := tele_tsum g 0 hsD (cpow_tend_zero1 N hN s hs0)
  rw [tsum_congr hD, (emF_summable N hN s hs0 hs).tsum_add hsD, htel]
  simp [hg]
  ring

theorem emF_tail_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖∑' k : ℕ, emF ((N:ℝ) + k) s‖ ≤
      ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 720 * ((N:ℝ) ^ (-(s.re+4)) + (N:ℝ) ^ (-(s.re+3)) / (s.re+3)) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hS := sum_sigc N hN (s.re + 3) (by linarith)
  rw [show -(s.re + 3 + 1) = -(s.re + 4) by ring] at hS
  have hb : ∀ k : ℕ, ‖emF ((N:ℝ) + k) s‖ ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 720 * ((N:ℝ) + k) ^ (-(s.re+4)) := by
    intro k
    have := emF_bound ((N:ℝ) + k) (by positivity) s hs0 hs
    refine this.trans (le_of_eq ?_); ring
  have hsn : Summable (fun k : ℕ => ‖emF ((N:ℝ) + k) s‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hb (hS.1.mul_left _)
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  refine (Summable.tsum_le_tsum hb hsn (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hS.2 (by positivity)

/-- Fourth-order Euler-Maclaurin certificate criterion. -/
theorem zeta_ne_zero_EM4 (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 720 * ((N:ℝ) ^ (-(s.re+4)) + (N:ℝ) ^ (-(s.re+3)) / (s.re+3)) <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s - (N:ℂ) ^ (-s) / 2 + (N : ℂ) ^ (1 - s) / (s - 1)
        + s * (N:ℂ) ^ (-s - 1) / 12‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin N hN s h0 h1
  rw [hz] at e
  have hT := emTail_eq_F N hN s h0 h1
  have hb := emF_tail_bound N hN s h0 h1
  have : ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s - (N:ℂ) ^ (-s) / 2 + (N : ℂ) ^ (1 - s) / (s - 1)
      + s * (N:ℂ) ^ (-s - 1) / 12 = ∑' k : ℕ, emF ((N:ℝ) + k) s := by
    unfold emTail at hT
    linear_combination -e + hT
  rw [this] at h
  linarith


theorem mainQ4_eq (M : ℕ) (s : ℂ) (h1 : s ≠ 1) :
    (s - 1) * (∑ n ∈ Finset.range (M+1), 1 / ((n : ℂ) + 1) ^ s - (((M+1:ℕ)):ℂ) ^ (-s) / 2
        + (((M+1:ℕ)) : ℂ) ^ (1 - s) / (s - 1) + s * (((M+1:ℕ)):ℂ) ^ (-s - 1) / 12)
      = ∑ n ∈ Finset.range M, (s - 1) * (((n+1:ℕ)):ℂ)^(-s)
        + ((s - 1)/2 + ((M+1:ℕ):ℂ) + s * (s - 1) / (12 * ((M+1:ℕ):ℂ))) * (((M+1:ℕ)):ℂ)^(-s) := by
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hM0 : (((M+1:ℕ)):ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero M)
  have e3 : (((M+1:ℕ)):ℂ) ^ (-s - 1) = (((M+1:ℕ)):ℂ) ^ (-s) / ((M+1:ℕ):ℂ) := by
    rw [Complex.cpow_sub _ _ hM0, Complex.cpow_one]
  have hQ := mainQ_eq M s h1
  rw [mul_add, hQ, e3]
  field_simp
  ring

theorem zeta_ne_zero_projN4 (M : ℕ) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) (α β ℓ : ℝ)
    (hab : α^2 + β^2 ≤ 1) (hl : 0 ≤ ℓ)
    (hproj : ℓ ≤ ∑ n ∈ Finset.range M, tproj α β (n+1) (s.re - 1) s.im s.re s.im
        + tproj α β (M+1) ((s.re - 1)/2 + (M+1:ℕ) + (s.re^2 - s.re - s.im^2)/(12*(M+1:ℕ)))
            (s.im/2 + (2*s.re*s.im - s.im)/(12*(M+1:ℕ))) s.re s.im)
    (hK : (s.re^2+s.im^2)*((s.re+1)^2+s.im^2)*((s.re+2)^2+s.im^2)*((s.re+3)^2+s.im^2)*((s.re-1)^2+s.im^2)
        * (((M+1:ℕ):ℝ) ^ (-(s.re+4)) + ((M+1:ℕ):ℝ) ^ (-(s.re+3)) / (s.re+3))^2 < 518400 * ℓ^2) :
    riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_EM4 (M+1) (by omega) s h0 h1
  set Mn := ∑ n ∈ Finset.range (M+1), 1 / ((n : ℂ) + 1) ^ s - (((M+1:ℕ)):ℂ) ^ (-s) / 2
        + (((M+1:ℕ)) : ℂ) ^ (1 - s) / (s - 1) + s * (((M+1:ℕ)):ℂ) ^ (-s - 1) / 12 with hMn
  have hQ := mainQ4_eq M s h1
  rw [← hMn] at hQ
  have hpr : ℓ ≤ α * ((s - 1) * Mn).re + β * ((s - 1) * Mn).im := by
    rw [hQ]
    simp only [Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum]
    have ht : ∀ n ∈ Finset.range M, α * ((s - 1) * (((n+1:ℕ)):ℂ)^(-s)).re + β * ((s - 1) * (((n+1:ℕ)):ℂ)^(-s)).im
        = tproj α β (n+1) (s.re - 1) s.im s.re s.im := by
      intro n _
      rw [tproj_eq α β (n+1) (Nat.succ_pos n) (s - 1) s]; simp
    set z : ℂ := (s - 1)/2 + ((M+1:ℕ):ℂ) + s * (s - 1) / (12 * ((M+1:ℕ):ℂ)) with hz
    have hl2 := tproj_eq α β (M+1) (Nat.succ_pos M) z s
    have hN0 : ((M+1:ℕ):ℝ) ≠ 0 := by positivity
    have e3 : z.re = (s.re - 1)/2 + (M+1:ℕ) + (s.re^2 - s.re - s.im^2)/(12*(M+1:ℕ)) := by
      rw [hz]
      simp only [Complex.add_re, Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_apply]
      field_simp
      ring
    have e4 : z.im = s.im/2 + (2*s.re*s.im - s.im)/(12*(M+1:ℕ)) := by
      rw [hz]
      simp only [Complex.add_im, Complex.div_im, Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_apply]
      field_simp
      ring
    rw [e3, e4] at hl2
    have hs : α * ∑ n ∈ Finset.range M, ((s - 1) * (((n+1:ℕ)):ℂ)^(-s)).re
        + β * ∑ n ∈ Finset.range M, ((s - 1) * (((n+1:ℕ)):ℂ)^(-s)).im
        = ∑ n ∈ Finset.range M, tproj α β (n+1) (s.re - 1) s.im s.re s.im := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl ht
    nlinarith [hs, hl2, hproj]
  have hn := norm_ge_of_proj _ α β ℓ hab hl hpr
  rw [norm_mul] at hn
  have hu : 0 < ‖s - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  set B := ((M+1:ℕ):ℝ) ^ (-(s.re+4)) + ((M+1:ℕ):ℝ) ^ (-(s.re+3)) / (s.re+3) with hB
  have hB0 : 0 ≤ B := add_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
  have n2 : ∀ c : ℝ, ‖s + c‖^2 = (s.re + c)^2 + s.im^2 := by
    intro c; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h1' := n2 1; have h2' := n2 2; have h3' := n2 3
  push_cast at h1' h2' h3'
  have hA : 0 ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s - 1‖ * B := by positivity
  have hsq : (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s - 1‖ * B)^2 < (720*ℓ)^2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hs2, h1', h2', h3', hu2]; nlinarith [hK]
  have hlt : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s - 1‖ * B < 720*ℓ :=
    (pow_lt_pow_iff_left₀ hA (by positivity) (by norm_num)).1 hsq
  have h12 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 720 * B * ‖s - 1‖ < ‖Mn‖ * ‖s - 1‖ := by nlinarith
  exact lt_of_mul_lt_mul_right h12 hu.le

theorem K_box4 (N : ℕ) (hN : 0 < N) (σ τ a b t1 ρ1 ℓ : ℝ) (ha : 0 < a) (h1 : a ≤ σ) (h2 : σ ≤ b) (hb : b ≤ 1)
    (h3 : 0 ≤ τ) (h4 : τ ≤ t1) (hρ : (N:ℝ)^(-σ) ≤ ρ1)
    (hfin : (b^2+t1^2)*((b+1)^2+t1^2)*((b+2)^2+t1^2)*((b+3)^2+t1^2)*((1-a)^2+t1^2)
        *(ρ1/(N:ℝ)^4 + ρ1/((N:ℝ)^3*(a+3)))^2 < 518400*ℓ^2) :
    (σ^2+τ^2)*((σ+1)^2+τ^2)*((σ+2)^2+τ^2)*((σ+3)^2+τ^2)*((σ-1)^2+τ^2)
      * ((N:ℝ) ^ (-(σ+4)) + (N:ℝ) ^ (-(σ+3)) / (σ+3))^2 < 518400 * ℓ^2 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have e4 := rpow_shift N hN σ 4
  have e3 := rpow_shift N hN σ 3
  push_cast at e3 e4
  rw [e3, e4]
  set ρ := (N:ℝ)^(-σ)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : 0 ≤ ρ1 := le_trans hρ0.le hρ
  have hσ3 : 0 < σ + 3 := by linarith
  have hB : ρ/(N:ℝ)^4 + ρ/(N:ℝ)^3/(σ+3) ≤ ρ1/(N:ℝ)^4 + ρ1/((N:ℝ)^3*(a+3)) := by
    have i1 : ρ/(N:ℝ)^4 ≤ ρ1/(N:ℝ)^4 := div_le_div_of_nonneg_right hρ (by positivity)
    have i2 : ρ/(N:ℝ)^3/(σ+3) ≤ ρ1/((N:ℝ)^3*(a+3)) := by
      rw [div_div]
      exact div_le_div₀ hρ1 hρ (by positivity) (by nlinarith [pow_pos hN' 3])
    linarith
  have hB0 : 0 ≤ ρ/(N:ℝ)^4 + ρ/(N:ℝ)^3/(σ+3) :=
    add_nonneg (div_nonneg hρ0.le (by positivity)) (div_nonneg (div_nonneg hρ0.le (by positivity)) hσ3.le)
  have hB2 := pow_le_pow_left₀ hB0 hB 2
  have s1 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
  have s2 : τ^2 ≤ t1^2 := pow_le_pow_left₀ h3 h4 2
  have s3 : (σ+1)^2 ≤ (b+1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have s5 : (σ+2)^2 ≤ (b+2)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have s6 : (σ+3)^2 ≤ (b+3)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have s4 : (1-σ)^2 ≤ (1-a)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e5 : (σ-1)^2+τ^2 ≤ (1-a)^2+t1^2 := by
    have : (σ-1)^2 = (1-σ)^2 := by ring
    linarith
  have hL : (σ^2+τ^2)*((σ+1)^2+τ^2)*((σ+2)^2+τ^2)*((σ+3)^2+τ^2)*((σ-1)^2+τ^2) ≤
      (b^2+t1^2)*((b+1)^2+t1^2)*((b+2)^2+t1^2)*((b+3)^2+t1^2)*((1-a)^2+t1^2) := by
    apply mul_le_mul _ e5 (by positivity) (by positivity)
    apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
    apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hP : 0 ≤ (b^2+t1^2)*((b+1)^2+t1^2)*((b+2)^2+t1^2)*((b+3)^2+t1^2)*((1-a)^2+t1^2) := by positivity
  have := mul_le_mul hL hB2 (sq_nonneg _) hP
  linarith

/-- box bounds for the quadratic atoms σ², τ², στ. -/
theorem box_quad (σ τ a b t0 t1 : ℝ) (ha : 0 ≤ a) (h1 : a ≤ σ) (h2 : σ ≤ b) (ht : 0 ≤ t0) (h3 : t0 ≤ τ) (h4 : τ ≤ t1) :
    (a^2 ≤ σ^2 ∧ σ^2 ≤ b^2) ∧ (t0^2 ≤ τ^2 ∧ τ^2 ≤ t1^2) ∧ (a*t0 ≤ σ*τ ∧ σ*τ ≤ b*t1) := by
  refine ⟨⟨pow_le_pow_left₀ ha h1 2, pow_le_pow_left₀ (by linarith) h2 2⟩,
    ⟨pow_le_pow_left₀ ht h3 2, pow_le_pow_left₀ (by linarith) h4 2⟩,
    ⟨mul_le_mul h1 h3 ht (by linarith), mul_le_mul h2 h4 (by linarith) (by linarith)⟩⟩

-- @@PRELUDE_END
theorem cs34_0 : ((-49377311208927/50000000000000) ≤ Real.cos (39251/4096) ∧ Real.cos (39251/4096) ≤ (-24688652665639/25000000000000)) ∧ ((-3933247569781/25000000000000) ≤ Real.sin (39251/4096) ∧ Real.sin (39251/4096) ≤ (-15732908903153/100000000000000)) := by
  have h0 := trig_base (39251/67108864) (12499997861931/12500000000000) (1999999657909/2000000000000) (29244272233/50000000000000) (14622136117/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (39251/67108864) (12499997861931/12500000000000) (1999999657909/2000000000000) (29244272233/50000000000000) (14622136117/25000000000000) (49999982895449/50000000000000) (99999965790903/100000000000000) (24999982895449/25000000000000) (49999965790903/50000000000000) (116977068923/100000000000000) (913883351/781250000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39251/67108864) = (39251/33554432) by norm_num] at h1
  have h2 := trig_dbl (39251/33554432) (24999982895449/25000000000000) (49999965790903/50000000000000) (116977068923/100000000000000) (913883351/781250000000) (49999931581819/50000000000000) (99999863163659/100000000000000) (24999931581819/25000000000000) (49999863163659/50000000000000) (116976988889/50000000000000) (233953977789/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39251/33554432) = (39251/16777216) by norm_num] at h2
  have h3 := trig_dbl (39251/16777216) (24999931581819/25000000000000) (49999863163659/50000000000000) (116976988889/50000000000000) (233953977789/100000000000000) (999994526553/1000000000000) (19999890531077/20000000000000) (499994526553/500000000000) (9999890531077/10000000000000) (467906675019/100000000000000) (233953337521/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39251/16777216) = (39251/8388608) by norm_num] at h3
  have h4 := trig_dbl (39251/8388608) (499994526553/500000000000) (9999890531077/10000000000000) (467906675019/100000000000000) (233953337521/50000000000000) (99997810633183/100000000000000) (24999452658381/25000000000000) (49997810633183/50000000000000) (12499452658381/12500000000000) (233950776447/25000000000000) (935803105837/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39251/8388608) = (39251/4194304) by norm_num] at h4
  have h5 := trig_dbl (39251/4194304) (49997810633183/50000000000000) (12499452658381/12500000000000) (233950776447/25000000000000) (935803105837/100000000000000) (19998248544893/20000000000000) (9999124272583/10000000000000) (9998248544893/10000000000000) (4999124272583/5000000000000) (74860970357/4000000000000) (1871524259037/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39251/4194304) = (39251/2097152) by norm_num] at h5
  have h6 := trig_dbl (39251/2097152) (9998248544893/10000000000000) (4999124272583/5000000000000) (74860970357/4000000000000) (1871524259037/100000000000000) (49982486982727/50000000000000) (19992994794183/20000000000000) (24982486982727/25000000000000) (9992994794183/10000000000000) (748478587941/20000000000000) (7309361211/195312500000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39251/2097152) = (39251/1048576) by norm_num] at h6
  have h7 := trig_dbl (39251/1048576) (24982486982727/25000000000000) (9992994794183/10000000000000) (748478587941/20000000000000) (7309361211/195312500000) (99859944934739/100000000000000) (99859944956569/100000000000000) (49859944934739/50000000000000) (49859944956569/50000000000000) (3739771316017/50000000000000) (3739771316753/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39251/1048576) = (39251/524288) by norm_num] at h7
  have h8 := trig_dbl (39251/524288) (49859944934739/50000000000000) (49859944956569/50000000000000) (3739771316017/50000000000000) (3739771316753/50000000000000) (3107517636119/3125000000000) (24860141110721/25000000000000) (1545017636119/1562500000000) (12360141110721/12500000000000) (14917183350809/100000000000000) (14917183360277/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39251/524288) = (39251/262144) by norm_num] at h8
  have h9 := trig_dbl (39251/262144) (1545017636119/1562500000000) (12360141110721/12500000000000) (14917183350809/100000000000000) (14917183360277/100000000000000) (97774776152831/100000000000000) (97774776497239/100000000000000) (47774776152831/50000000000000) (47774776497239/50000000000000) (14750279269261/50000000000000) (7375139652301/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39251/262144) = (39251/131072) by norm_num] at h9
  have h10 := trig_dbl (39251/131072) (47774776152831/50000000000000) (47774776497239/50000000000000) (14750279269261/50000000000000) (7375139652301/25000000000000) (22824292364531/25000000000000) (45648585387223/50000000000000) (10324292364531/12500000000000) (20648585387223/25000000000000) (11275060644491/20000000000000) (56375303763937/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39251/131072) = (39251/65536) by norm_num] at h10
  have h11 := trig_dbl (39251/65536) (10324292364531/12500000000000) (20648585387223/25000000000000) (11275060644491/20000000000000) (56375303763937/100000000000000) (1705456205253/2500000000000) (68218252558951/100000000000000) (455456205253/1250000000000) (18218252558951/50000000000000) (93125618017233/100000000000000) (93125621880023/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39251/65536) = (39251/32768) by norm_num] at h11
  have h12 := trig_dbl (39251/32768) (455456205253/1250000000000) (18218252558951/50000000000000) (93125618017233/100000000000000) (93125621880023/100000000000000) (13276182713821/100000000000000) (13276189052069/100000000000000) (-36723817286179/50000000000000) (-36723810947931/50000000000000) (1357268499007/2000000000000) (33931721982393/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39251/32768) = (39251/16384) by norm_num] at h12
  have h13 := trig_dbl (39251/16384) (-36723817286179/50000000000000) (-36723810947931/50000000000000) (1357268499007/2000000000000) (33931721982393/50000000000000) (2157821264863/4000000000000) (53945550242747/100000000000000) (157821264863/2000000000000) (3945550242747/50000000000000) (-49844094331473/50000000000000) (-9968814352623/10000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39251/16384) = (39251/8192) by norm_num] at h13
  have h14 := trig_dbl (39251/8192) (157821264863/2000000000000) (3945550242747/50000000000000) (-49844094331473/50000000000000) (-9968814352623/10000000000000) (622688791073/100000000000000) (311347334361/50000000000000) (-49377311208927/50000000000000) (-24688652665639/25000000000000) (-3933247569781/25000000000000) (-15732908903153/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39251/8192) = (39251/4096) by norm_num] at h14
  exact h14

theorem cs34_1 : ((-21698838099999/25000000000000) ≤ Real.cos (62211/4096) ∧ Real.cos (62211/4096) ≤ (-43397638158353/50000000000000)) ∧ ((3104031907663/6250000000000) ≤ Real.sin (62211/4096) ∧ Real.sin (62211/4096) ≤ (24832352223663/50000000000000)) := by
  have h0 := trig_base (62211/67108864) (1999999140641/2000000000000) (49999978516029/50000000000000) (92701600621/100000000000000) (9270160063/10000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (62211/67108864) (1999999140641/2000000000000) (49999978516029/50000000000000) (92701600621/100000000000000) (9270160063/10000000000000) (49999957032059/50000000000000) (19999982812827/20000000000000) (24999957032059/25000000000000) (9999982812827/10000000000000) (92701560789/50000000000000) (185403121597/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62211/67108864) = (62211/33554432) by norm_num] at h1
  have h2 := trig_dbl (62211/33554432) (24999957032059/25000000000000) (9999982812827/10000000000000) (92701560789/50000000000000) (185403121597/100000000000000) (99999656256767/100000000000000) (24999914064209/25000000000000) (49999656256767/50000000000000) (12499914064209/12500000000000) (92701401461/25000000000000) (370805605883/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62211/33554432) = (62211/16777216) by norm_num] at h2
  have h3 := trig_dbl (62211/16777216) (49999656256767/50000000000000) (12499914064209/12500000000000) (92701401461/25000000000000) (370805605883/100000000000000) (49999312515897/50000000000000) (99998625032071/100000000000000) (24999312515897/25000000000000) (49998625032071/50000000000000) (741606113211/100000000000000) (741606113291/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62211/16777216) = (62211/8388608) by norm_num] at h3
  have h4 := trig_dbl (62211/8388608) (24999312515897/25000000000000) (49998625032071/50000000000000) (741606113211/100000000000000) (741606113291/100000000000000) (99994500202797/100000000000000) (49997250101953/50000000000000) (49994500202797/50000000000000) (24997250101953/25000000000000) (370792859757/25000000000000) (741585719599/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62211/8388608) = (62211/4194304) by norm_num] at h4
  have h5 := trig_dbl (62211/4194304) (49994500202797/50000000000000) (24997250101953/25000000000000) (370792859757/25000000000000) (741585719599/50000000000000) (49989001010549/50000000000000) (19995600405107/20000000000000) (24989001010549/25000000000000) (9995600405107/10000000000000) (296601659237/10000000000000) (2966016592777/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62211/4194304) = (62211/2097152) by norm_num] at h5
  have h6 := trig_dbl (62211/2097152) (24989001010549/25000000000000) (9995600405107/10000000000000) (296601659237/10000000000000) (2966016592777/100000000000000) (19982405488167/20000000000000) (6244501716161/6250000000000) (9982405488167/10000000000000) (3119501716161/3125000000000) (5929423329923/100000000000000) (92647239551/1562500000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62211/2097152) = (62211/1048576) by norm_num] at h6
  have h7 := trig_dbl (62211/1048576) (9982405488167/10000000000000) (3119501716161/3125000000000) (5929423329923/100000000000000) (92647239551/1562500000000) (49824209665093/50000000000000) (49824209700513/50000000000000) (24824209665093/25000000000000) (24824209700513/25000000000000) (11837981598057/100000000000000) (11837981604943/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62211/1048576) = (62211/524288) by norm_num] at h7
  have h8 := trig_dbl (62211/524288) (24824209665093/25000000000000) (24824209700513/25000000000000) (11837981598057/100000000000000) (11837981604943/100000000000000) (98598621679439/100000000000000) (98598621960807/100000000000000) (48598621679439/50000000000000) (48598621960807/50000000000000) (11754741488067/50000000000000) (11754741511677/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62211/524288) = (62211/262144) by norm_num] at h8
  have h9 := trig_dbl (62211/262144) (48598621679439/50000000000000) (48598621960807/50000000000000) (11754741488067/50000000000000) (11754741511677/50000000000000) (94473041165649/100000000000000) (47236521129789/50000000000000) (44473041165649/50000000000000) (22236521129789/25000000000000) (45701138761453/100000000000000) (571264238973/1250000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62211/262144) = (62211/131072) by norm_num] at h9
  have h10 := trig_dbl (62211/131072) (44473041165649/50000000000000) (22236521129789/25000000000000) (45701138761453/100000000000000) (571264238973/1250000000000) (3955702781043/5000000000000) (79114059512889/100000000000000) (1455702781043/2500000000000) (29114059512889/50000000000000) (16259749003641/20000000000000) (81298747651943/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62211/131072) = (62211/65536) by norm_num] at h10
  have h11 := trig_dbl (62211/65536) (1455702781043/2500000000000) (29114059512889/50000000000000) (16259749003641/20000000000000) (81298747651943/100000000000000) (33905129387781/100000000000000) (16952569226401/50000000000000) (-16094870612219/50000000000000) (-8047430773599/25000000000000) (18935489474929/20000000000000) (94677463098481/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62211/65536) = (62211/32768) by norm_num] at h11
  have h12 := trig_dbl (62211/32768) (-16094870612219/50000000000000) (-8047430773599/25000000000000) (18935489474929/20000000000000) (94677463098481/100000000000000) (5180891364469/50000000000000) (10361794400963/100000000000000) (-19819108635531/25000000000000) (-39638205599037/50000000000000) (-1904776898079/3125000000000) (-60952816285481/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62211/32768) = (62211/16384) by norm_num] at h12
  have h13 := trig_dbl (62211/16384) (-19819108635531/25000000000000) (-39638205599037/50000000000000) (-1904776898079/3125000000000) (-60952816285481/100000000000000) (62847493724461/100000000000000) (62847530737117/100000000000000) (12847493724461/50000000000000) (12847530737117/50000000000000) (96642410550569/100000000000000) (96642509489863/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62211/16384) = (62211/8192) by norm_num] at h13
  have h14 := trig_dbl (62211/8192) (12847493724461/50000000000000) (12847530737117/50000000000000) (96642410550569/100000000000000) (96642509489863/100000000000000) (3301161900001/50000000000000) (6602361841647/100000000000000) (-21698838099999/25000000000000) (-43397638158353/50000000000000) (3104031907663/6250000000000) (24832352223663/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62211/8192) = (62211/4096) by norm_num] at h14
  exact h14

theorem cs34_2 : ((4752473127113/5000000000000) ≤ Real.cos (39251/2048) ∧ Real.cos (39251/2048) ≤ (4752475448893/5000000000000)) ∧ ((15536972933203/50000000000000) ≤ Real.sin (39251/2048) ∧ Real.sin (39251/2048) ≤ (15537055145187/50000000000000)) := by
  have h := trig_dbl (39251/4096) (-49377311208927/50000000000000) (-24688652665639/25000000000000) (-3933247569781/25000000000000) (-15732908903153/100000000000000) (9752473127113/10000000000000) (9752475448893/10000000000000) (4752473127113/5000000000000) (4752475448893/5000000000000) (15536972933203/50000000000000) (15537055145187/50000000000000) cs34_0.1 cs34_0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39251/4096) = (39251/2048) by norm_num] at h
  exact h

theorem cs34_3 : ((-48327985216107/50000000000000) ≤ Real.cos (45569/2048) ∧ Real.cos (45569/2048) ≤ (-24163978168731/25000000000000)) ∧ ((-6411101559593/25000000000000) ≤ Real.sin (45569/2048) ∧ Real.sin (45569/2048) ≤ (-25644147618913/100000000000000)) := by
  have h0 := trig_base (45569/67108864) (49999988472921/50000000000000) (49999988472923/50000000000000) (2121971757/3125000000000) (16975774057/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (45569/67108864) (49999988472921/50000000000000) (49999988472923/50000000000000) (2121971757/3125000000000) (16975774057/25000000000000) (99999953891689/100000000000000) (49999976945849/50000000000000) (49999953891689/50000000000000) (24999976945849/25000000000000) (135806161139/100000000000000) (33951540287/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45569/67108864) = (45569/33554432) by norm_num] at h1
  have h2 := trig_dbl (45569/33554432) (49999953891689/50000000000000) (24999976945849/25000000000000) (135806161139/100000000000000) (33951540287/25000000000000) (99999815566841/100000000000000) (49999907783439/50000000000000) (49999815566841/50000000000000) (24999907783439/25000000000000) (135806035903/50000000000000) (10864482873/4000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45569/33554432) = (45569/16777216) by norm_num] at h2
  have h3 := trig_dbl (45569/16777216) (49999815566841/50000000000000) (24999907783439/25000000000000) (135806035903/50000000000000) (10864482873/4000000000000) (24999815567181/25000000000000) (99999262268873/100000000000000) (12499815567181/12500000000000) (49999262268873/50000000000000) (543222139841/100000000000000) (13580553497/2500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45569/16777216) = (45569/8388608) by norm_num] at h3
  have h4 := trig_dbl (45569/8388608) (12499815567181/12500000000000) (49999262268873/50000000000000) (543222139841/100000000000000) (13580553497/2500000000000) (19999409819333/20000000000000) (49998524548631/50000000000000) (9999409819333/10000000000000) (24998524548631/25000000000000) (1086428249603/100000000000000) (217285649937/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45569/8388608) = (45569/4194304) by norm_num] at h4
  have h5 := trig_dbl (45569/4194304) (9999409819333/10000000000000) (24998524548631/25000000000000) (1086428249603/100000000000000) (217285649937/20000000000000) (99988196734973/100000000000000) (49994098368681/50000000000000) (49988196734973/50000000000000) (24994098368681/25000000000000) (271591032677/12500000000000) (2172728261607/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45569/4194304) = (45569/2097152) by norm_num] at h5
  have h6 := trig_dbl (45569/2097152) (49988196734973/50000000000000) (24994098368681/25000000000000) (271591032677/12500000000000) (2172728261607/100000000000000) (49976396256287/50000000000000) (99952792522129/100000000000000) (24976396256287/25000000000000) (49952792522129/50000000000000) (4344430711331/100000000000000) (2172215355961/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45569/2097152) = (45569/1048576) by norm_num] at h6
  have h7 := trig_dbl (45569/1048576) (24976396256287/25000000000000) (49952792522129/50000000000000) (4344430711331/100000000000000) (2172215355961/50000000000000) (9981125919217/10000000000000) (19962251846071/20000000000000) (4981125919217/5000000000000) (9962251846071/10000000000000) (4340328918167/50000000000000) (8680657839177/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45569/1048576) = (45569/524288) by norm_num] at h7
  have h8 := trig_dbl (45569/524288) (4981125919217/5000000000000) (9962251846071/10000000000000) (4340328918167/50000000000000) (8680657839177/100000000000000) (99246461692381/100000000000000) (49623230922273/50000000000000) (49246461692381/50000000000000) (24623230922273/25000000000000) (8647889948883/50000000000000) (17295779916691/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45569/524288) = (45569/262144) by norm_num] at h8
  have h9 := trig_dbl (45569/262144) (49246461692381/50000000000000) (24623230922273/25000000000000) (8647889948883/50000000000000) (17295779916691/100000000000000) (19401711913753/20000000000000) (48504280084127/50000000000000) (9401711913753/10000000000000) (23504280084127/25000000000000) (34070238487007/100000000000000) (851755965739/2500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45569/262144) = (45569/131072) by norm_num] at h9
  have h10 := trig_dbl (45569/131072) (9401711913753/10000000000000) (23504280084127/25000000000000) (34070238487007/100000000000000) (851755965739/2500000000000) (17678437381841/20000000000000) (17678437832739/20000000000000) (7678437381841/10000000000000) (7678437832739/10000000000000) (64063713417539/100000000000000) (32031857251289/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45569/131072) = (45569/65536) by norm_num] at h10
  have h11 := trig_dbl (45569/65536) (7678437381841/10000000000000) (7678437832739/10000000000000) (64063713417539/100000000000000) (32031857251289/50000000000000) (58958400626853/100000000000000) (29479203775619/50000000000000) (8958400626853/50000000000000) (4479203775619/25000000000000) (24595460596239/25000000000000) (49190924914239/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45569/65536) = (45569/32768) by norm_num] at h11
  have h12 := trig_dbl (45569/32768) (8958400626853/50000000000000) (4479203775619/25000000000000) (24595460596239/25000000000000) (49190924914239/50000000000000) (100316177239/3125000000000) (802530658541/25000000000000) (-1462183822761/1562500000000) (-11697469341459/12500000000000) (35253758339693/100000000000000) (35253788256329/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45569/32768) = (45569/16384) by norm_num] at h12
  have h13 := trig_dbl (45569/16384) (-1462183822761/1562500000000) (-11697469341459/12500000000000) (35253758339693/100000000000000) (35253788256329/100000000000000) (43785852478199/50000000000000) (43785861766021/50000000000000) (18785852478199/25000000000000) (18785861766021/25000000000000) (-65980824165691/100000000000000) (-32990380587981/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45569/16384) = (45569/8192) by norm_num] at h13
  have h14 := trig_dbl (45569/8192) (18785852478199/25000000000000) (18785861766021/25000000000000) (-65980824165691/100000000000000) (-32990380587981/50000000000000) (7058165066653/12500000000000) (7058172045841/12500000000000) (808165066653/6250000000000) (808172045841/6250000000000) (-19832106271757/20000000000000) (-12395048458509/12500000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45569/8192) = (45569/4096) by norm_num] at h14
  have h15 := trig_dbl (45569/4096) (808165066653/6250000000000) (808172045841/6250000000000) (-19832106271757/20000000000000) (-12395048458509/12500000000000) (1672014783893/100000000000000) (836021831269/50000000000000) (-48327985216107/50000000000000) (-24163978168731/25000000000000) (-6411101559593/25000000000000) (-25644147618913/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45569/4096) = (45569/2048) by norm_num] at h15
  exact h15

theorem cs34_4 : ((46764021012881/50000000000000) ≤ Real.cos (50731/2048) ∧ Real.cos (50731/2048) ≤ (46764056810461/50000000000000)) ∧ ((-35390761824891/100000000000000) ≤ Real.sin (50731/2048) ∧ Real.sin (50731/2048) ≤ (-17695276288299/50000000000000)) := by
  have h0 := trig_base (50731/67108864) (99999971426917/100000000000000) (99999971426921/100000000000000) (1511901473/2000000000000) (15119014731/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (50731/67108864) (99999971426917/100000000000000) (99999971426921/100000000000000) (1511901473/2000000000000) (15119014731/20000000000000) (49999971426921/50000000000000) (99999942853851/100000000000000) (24999971426921/25000000000000) (49999942853851/50000000000000) (1511901041/1000000000000) (151190104111/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50731/67108864) = (50731/33554432) by norm_num] at h1
  have h2 := trig_dbl (50731/33554432) (24999971426921/25000000000000) (49999942853851/50000000000000) (1511901041/1000000000000) (151190104111/100000000000000) (49999885707749/50000000000000) (19999954283107/20000000000000) (24999885707749/25000000000000) (9999954283107/10000000000000) (151189931301/50000000000000) (2419038901/800000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50731/33554432) = (50731/16777216) by norm_num] at h2
  have h3 := trig_dbl (50731/16777216) (24999885707749/25000000000000) (9999954283107/10000000000000) (151189931301/50000000000000) (2419038901/800000000000) (49999542832041/50000000000000) (99999085664231/100000000000000) (24999542832041/25000000000000) (49999085664231/50000000000000) (604756960429/100000000000000) (604756960477/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50731/16777216) = (50731/8388608) by norm_num] at h3
  have h4 := trig_dbl (50731/8388608) (24999542832041/25000000000000) (49999085664231/50000000000000) (604756960429/100000000000000) (604756960477/100000000000000) (12499542836221/12500000000000) (19999268538073/20000000000000) (6249542836221/6250000000000) (9999268538073/10000000000000) (1209491802817/100000000000000) (604745901459/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50731/8388608) = (50731/4194304) by norm_num] at h4
  have h5 := trig_dbl (50731/4194304) (6249542836221/6250000000000) (9999268538073/10000000000000) (1209491802817/100000000000000) (604745901459/50000000000000) (24996342823527/25000000000000) (99985371296497/100000000000000) (12496342823527/12500000000000) (49985371296497/50000000000000) (604701666541/25000000000000) (604701666599/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50731/4194304) = (50731/2097152) by norm_num] at h5
  have h6 := trig_dbl (50731/2097152) (12496342823527/12500000000000) (49985371296497/50000000000000) (604701666541/25000000000000) (604701666599/25000000000000) (99941493736393/100000000000000) (99941493745947/100000000000000) (49941493736393/50000000000000) (49941493745947/50000000000000) (2418098985937/50000000000000) (483619797257/10000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50731/2097152) = (50731/1048576) by norm_num] at h6
  have h7 := trig_dbl (50731/1048576) (49941493736393/50000000000000) (49941493745947/50000000000000) (2418098985937/50000000000000) (483619797257/10000000000000) (99766111864887/100000000000000) (99766111903059/100000000000000) (49766111864887/50000000000000) (49766111903059/50000000000000) (2415269507203/25000000000000) (9661078032051/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50731/1048576) = (50731/524288) by norm_num] at h7
  have h8 := trig_dbl (50731/524288) (49766111864887/50000000000000) (49766111903059/50000000000000) (2415269507203/25000000000000) (9661078032051/100000000000000) (99066635605937/100000000000000) (12383329469739/12500000000000) (49066635605937/50000000000000) (6133329469739/6250000000000) (1923177159669/10000000000000) (1923177161789/10000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50731/524288) = (50731/262144) by norm_num] at h8
  have h9 := trig_dbl (50731/262144) (49066635605937/50000000000000) (6133329469739/6250000000000) (1923177159669/10000000000000) (1923177161789/10000000000000) (12037673648429/12500000000000) (19260277956797/20000000000000) (5787673648429/6250000000000) (9260277956797/10000000000000) (7549106631931/20000000000000) (1509821332727/4000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50731/262144) = (50731/131072) by norm_num] at h9
  have h10 := trig_dbl (50731/131072) (5787673648429/6250000000000) (9260277956797/10000000000000) (7549106631931/20000000000000) (1509821332727/4000000000000) (85752745627441/100000000000000) (85752747837141/100000000000000) (35752745627441/50000000000000) (35752747837141/50000000000000) (17476706209123/25000000000000) (69906826030769/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50731/131072) = (50731/65536) by norm_num] at h10
  have h11 := trig_dbl (50731/65536) (35752745627441/50000000000000) (35752747837141/50000000000000) (17476706209123/25000000000000) (69906826030769/100000000000000) (2556517639801/5000000000000) (6391294889531/12500000000000) (56517639801/2500000000000) (141294889531/6250000000000) (49987218520023/50000000000000) (99974444926919/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50731/65536) = (50731/32768) by norm_num] at h11
  have h12 := trig_dbl (50731/32768) (56517639801/2500000000000) (141294889531/6250000000000) (49987218520023/50000000000000) (99974444926919/100000000000000) (25553948869/50000000000000) (12777117317/25000000000000) (-24974446051131/25000000000000) (-12487222882683/12500000000000) (4520255377549/100000000000000) (22601405043/500000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50731/32768) = (50731/16384) by norm_num] at h12
  have h13 := trig_dbl (50731/16384) (-24974446051131/25000000000000) (-12487222882683/12500000000000) (4520255377549/100000000000000) (22601405043/500000000000) (99795670605953/100000000000000) (99795672889737/100000000000000) (49795670605953/50000000000000) (49795672889737/50000000000000) (-9031321134819/100000000000000) (-564454363861/6250000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50731/16384) = (50731/8192) by norm_num] at h13
  have h14 := trig_dbl (50731/8192) (49795670605953/50000000000000) (49795672889737/50000000000000) (-9031321134819/100000000000000) (-564454363861/6250000000000) (49592176221931/50000000000000) (24796090385417/25000000000000) (24592176221931/25000000000000) (12296090385417/12500000000000) (-3597765703933/20000000000000) (-3597745097589/20000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50731/8192) = (50731/4096) by norm_num] at h14
  have h15 := trig_dbl (50731/4096) (24592176221931/25000000000000) (12296090385417/12500000000000) (-3597765703933/20000000000000) (-3597745097589/20000000000000) (96764021012881/100000000000000) (96764056810461/100000000000000) (46764021012881/50000000000000) (46764056810461/50000000000000) (-35390761824891/100000000000000) (-17695276288299/50000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50731/4096) = (50731/2048) by norm_num] at h15
  exact h15

theorem cs34_5 : ((-6134372640877/6250000000000) ≤ Real.cos (39393/4096) ∧ Real.cos (39393/4096) ≤ (-49074974001119/50000000000000)) ∧ ((-19146484366941/100000000000000) ≤ Real.sin (39393/4096) ∧ Real.sin (39393/4096) ≤ (-9573200988929/50000000000000)) := by
  have h0 := trig_base (39393/67108864) (12499997846433/12500000000000) (49999991385733/50000000000000) (58700140919/100000000000000) (58700140921/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (39393/67108864) (12499997846433/12500000000000) (49999991385733/50000000000000) (58700140919/100000000000000) (58700140921/100000000000000) (9999996554293/10000000000000) (19999993108587/20000000000000) (4999996554293/5000000000000) (9999993108587/10000000000000) (117400261611/100000000000000) (7337516351/6250000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39393/67108864) = (39393/33554432) by norm_num] at h1
  have h2 := trig_dbl (39393/33554432) (4999996554293/5000000000000) (9999993108587/10000000000000) (117400261611/100000000000000) (7337516351/6250000000000) (99999862171767/100000000000000) (24999965542947/25000000000000) (49999862171767/50000000000000) (12499965542947/12500000000000) (234800361411/100000000000000) (117400180711/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39393/33554432) = (39393/16777216) by norm_num] at h2
  have h3 := trig_dbl (39393/16777216) (49999862171767/50000000000000) (12499965542947/12500000000000) (234800361411/100000000000000) (117400180711/50000000000000) (99999448687827/100000000000000) (12499931085989/12500000000000) (49999448687827/50000000000000) (6249931085989/6250000000000) (469599428337/100000000000000) (11739985709/2500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39393/16777216) = (39393/8388608) by norm_num] at h3
  have h4 := trig_dbl (39393/8388608) (49999448687827/50000000000000) (6249931085989/6250000000000) (469599428337/100000000000000) (11739985709/2500000000000) (19999558952693/20000000000000) (49998897381903/50000000000000) (9999558952693/10000000000000) (24998897381903/25000000000000) (469594250419/50000000000000) (939188500887/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39393/8388608) = (39393/4194304) by norm_num] at h4
  have h5 := trig_dbl (39393/4194304) (9999558952693/10000000000000) (24998897381903/25000000000000) (469594250419/50000000000000) (939188500887/100000000000000) (49995589624191/50000000000000) (99991179249747/100000000000000) (24995589624191/25000000000000) (49991179249747/50000000000000) (469573539091/25000000000000) (75131766259/4000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39393/4194304) = (39393/2097152) by norm_num] at h5
  have h6 := trig_dbl (39393/2097152) (24995589624191/25000000000000) (49991179249747/50000000000000) (469573539091/25000000000000) (75131766259/4000000000000) (49982360052877/50000000000000) (49982360055607/50000000000000) (24982360052877/25000000000000) (24982360055607/25000000000000) (3755925594079/100000000000000) (938981398601/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39393/2097152) = (39393/1048576) by norm_num] at h6
  have h7 := trig_dbl (39393/1048576) (24982360052877/25000000000000) (24982360055607/25000000000000) (3755925594079/100000000000000) (938981398601/25000000000000) (99858930209853/100000000000000) (99858930231679/100000000000000) (49858930209853/50000000000000) (49858930231679/50000000000000) (7506550841847/100000000000000) (3753275421659/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39393/1048576) = (39393/524288) by norm_num] at h7
  have h8 := trig_dbl (39393/524288) (49858930209853/50000000000000) (49858930231679/50000000000000) (7506550841847/100000000000000) (3753275421659/50000000000000) (99436516866839/100000000000000) (49718258476949/50000000000000) (49436516866839/50000000000000) (24718258476949/25000000000000) (7485371890807/50000000000000) (7485371895551/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39393/524288) = (39393/262144) by norm_num] at h8
  have h9 := trig_dbl (39393/262144) (49436516866839/50000000000000) (24718258476949/25000000000000) (7485371890807/50000000000000) (7485371895551/50000000000000) (9775876799701/10000000000000) (48879384170661/50000000000000) (4775876799701/5000000000000) (23879384170661/25000000000000) (5920811419751/20000000000000) (7401014292413/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39393/262144) = (39393/131072) by norm_num] at h9
  have h10 := trig_dbl (39393/131072) (4775876799701/5000000000000) (23879384170661/25000000000000) (5920811419751/20000000000000) (7401014292413/25000000000000) (91235996823689/100000000000000) (91235998139203/100000000000000) (41235996823689/50000000000000) (41235998139203/50000000000000) (56554131789987/100000000000000) (56554132333147/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39393/131072) = (39393/65536) by norm_num] at h10
  have h11 := trig_dbl (39393/65536) (41235996823689/50000000000000) (41235998139203/50000000000000) (56554131789987/100000000000000) (56554132333147/100000000000000) (68016297361731/100000000000000) (13603260340291/20000000000000) (18016297361731/50000000000000) (3603260340291/10000000000000) (18656527990867/20000000000000) (23320660956539/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39393/65536) = (39393/32768) by norm_num] at h11
  have h12 := trig_dbl (39393/32768) (18016297361731/50000000000000) (3603260340291/10000000000000) (18656527990867/20000000000000) (23320660956539/25000000000000) (3245869706263/25000000000000) (2596697015983/20000000000000) (-9254130293737/12500000000000) (-7403302984017/10000000000000) (67224311204183/100000000000000) (8403041273407/12500000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39393/32768) = (39393/16384) by norm_num] at h12
  have h13 := trig_dbl (39393/16384) (-9254130293737/12500000000000) (-7403302984017/10000000000000) (67224311204183/100000000000000) (8403041273407/12500000000000) (10961779014631/20000000000000) (10961782719163/20000000000000) (961779014631/10000000000000) (961782719163/10000000000000) (-99536433673931/100000000000000) (-99536388747283/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39393/16384) = (39393/8192) by norm_num] at h13
  have h14 := trig_dbl (39393/8192) (961779014631/10000000000000) (961782719163/10000000000000) (-99536433673931/100000000000000) (-99536388747283/100000000000000) (115627359123/12500000000000) (925025998881/100000000000000) (-6134372640877/6250000000000) (-49074974001119/50000000000000) (-19146484366941/100000000000000) (-9573200988929/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39393/8192) = (39393/4096) by norm_num] at h14
  exact h14

theorem cs34_6 : ((-22347805597929/25000000000000) ≤ Real.cos (15609/1024) ∧ Real.cos (15609/1024) ≤ (-22347786522789/25000000000000)) ∧ ((11206043364213/25000000000000) ≤ Real.sin (15609/1024) ∧ Real.sin (15609/1024) ≤ (2801524093441/6250000000000)) := by
  have h0 := trig_base (15609/16777216) (99999956720681/100000000000000) (9999995672069/10000000000000) (23259219151/25000000000000) (23259219153/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (15609/16777216) (99999956720681/100000000000000) (9999995672069/10000000000000) (23259219151/25000000000000) (23259219153/25000000000000) (4999995672069/5000000000000) (99999913441399/100000000000000) (2499995672069/2500000000000) (49999913441399/50000000000000) (46518418169/25000000000000) (186073672693/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15609/16777216) = (15609/8388608) by norm_num] at h1
  have h2 := trig_dbl (15609/8388608) (2499995672069/2500000000000) (49999913441399/50000000000000) (46518418169/25000000000000) (186073672693/100000000000000) (99999653765819/100000000000000) (12499956720737/12500000000000) (49999653765819/50000000000000) (6249956720737/6250000000000) (3721467011/1000000000000) (74429340227/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15609/8388608) = (15609/4194304) by norm_num] at h2
  have h3 := trig_dbl (15609/4194304) (49999653765819/50000000000000) (6249956720737/6250000000000) (3721467011/1000000000000) (74429340227/20000000000000) (99998615068071/100000000000000) (4999930753419/5000000000000) (49998615068071/50000000000000) (2499930753419/2500000000000) (744288248203/100000000000000) (29771529931/4000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15609/4194304) = (15609/2097152) by norm_num] at h3
  have h4 := trig_dbl (15609/2097152) (49998615068071/50000000000000) (2499930753419/2500000000000) (744288248203/100000000000000) (29771529931/4000000000000) (19998892069801/20000000000000) (49997230175121/50000000000000) (9998892069801/10000000000000) (24997230175121/25000000000000) (1488535264863/100000000000000) (1488535265017/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15609/2097152) = (15609/1048576) by norm_num] at h4
  have h5 := trig_dbl (15609/1048576) (9998892069801/10000000000000) (24997230175121/25000000000000) (1488535264863/100000000000000) (1488535265017/100000000000000) (99977842623529/100000000000000) (99977842628477/100000000000000) (49977842623529/50000000000000) (49977842628477/50000000000000) (2976740691091/100000000000000) (1488370345737/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15609/1048576) = (15609/524288) by norm_num] at h5
  have h6 := trig_dbl (15609/524288) (49977842623529/50000000000000) (49977842628477/50000000000000) (2976740691091/100000000000000) (1488370345737/50000000000000) (99911390132089/100000000000000) (99911390151873/100000000000000) (49911390132089/50000000000000) (49911390151873/50000000000000) (92981923619/1562500000000) (5950843112971/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15609/524288) = (15609/262144) by norm_num] at h6
  have h7 := trig_dbl (15609/262144) (49911390132089/50000000000000) (49911390151873/50000000000000) (92981923619/1562500000000) (5950843112971/100000000000000) (99645874596703/100000000000000) (996458746757/1000000000000) (49645874596703/50000000000000) (496458746757/500000000000) (2970148521587/25000000000000) (2970148523441/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15609/262144) = (15609/131072) by norm_num] at h7
  have h8 := trig_dbl (15609/131072) (49645874596703/50000000000000) (496458746757/500000000000) (2970148521587/25000000000000) (2970148523441/25000000000000) (49294257289431/50000000000000) (98588514892613/100000000000000) (24294257289431/25000000000000) (48588514892613/50000000000000) (11796449682903/50000000000000) (943715976723/4000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15609/131072) = (15609/65536) by norm_num] at h8
  have h9 := trig_dbl (15609/65536) (24294257289431/25000000000000) (48588514892613/50000000000000) (11796449682903/50000000000000) (943715976723/4000000000000) (94433749959211/100000000000000) (23608437794697/25000000000000) (44433749959211/50000000000000) (11108437794697/12500000000000) (45853757391723/100000000000000) (45853757789403/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15609/65536) = (15609/32768) by norm_num] at h9
  have h10 := trig_dbl (15609/32768) (44433749959211/50000000000000) (11108437794697/12500000000000) (45853757391723/100000000000000) (45853757789403/100000000000000) (78974325417507/100000000000000) (39487164876369/50000000000000) (28974325417507/50000000000000) (14487164876369/25000000000000) (16299635125073/20000000000000) (8149817856907/10000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15609/32768) = (15609/16384) by norm_num] at h10
  have h11 := trig_dbl (15609/16384) (28974325417507/50000000000000) (14487164876369/25000000000000) (16299635125073/20000000000000) (8149817856907/10000000000000) (33580461335983/100000000000000) (2098779461551/6250000000000) (-16419538664017/50000000000000) (-1026220538449/3125000000000) (47227093230049/50000000000000) (94454204004311/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15609/16384) = (15609/8192) by norm_num] at h11
  have h12 := trig_dbl (15609/8192) (-16419538664017/50000000000000) (-1026220538449/3125000000000) (47227093230049/50000000000000) (94454204004311/100000000000000) (10784036797793/100000000000000) (5392024998783/50000000000000) (-39215963202207/50000000000000) (-19607975001217/25000000000000) (-6203577818511/10000000000000) (-3101786434811/5000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15609/8192) = (15609/4096) by norm_num] at h12
  have h13 := trig_dbl (15609/4096) (-39215963202207/50000000000000) (-19607975001217/25000000000000) (-6203577818511/10000000000000) (-3101786434811/5000000000000) (7689453672967/12500000000000) (2460626831803/4000000000000) (1439453672967/6250000000000) (460626831803/2000000000000) (4865580069831/5000000000000) (48655855890551/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15609/4096) = (15609/2048) by norm_num] at h13
  have h14 := trig_dbl (15609/2048) (1439453672967/6250000000000) (460626831803/2000000000000) (4865580069831/5000000000000) (48655855890551/50000000000000) (2652194402071/50000000000000) (2652213477211/50000000000000) (-22347805597929/25000000000000) (-22347786522789/25000000000000) (11206043364213/25000000000000) (2801524093441/6250000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15609/2048) = (15609/1024) by norm_num] at h14
  exact h14

theorem cs34_7 : ((2316706146421/2500000000000) ≤ Real.cos (39393/2048) ∧ Real.cos (39393/2048) ≤ (1158353772617/1250000000000)) ∧ ((18792183585567/50000000000000) ≤ Real.sin (39393/2048) ∧ Real.sin (39393/2048) ≤ (18792267179127/50000000000000)) := by
  have h := trig_dbl (39393/4096) (-6134372640877/6250000000000) (-49074974001119/50000000000000) (-19146484366941/100000000000000) (-9573200988929/50000000000000) (4816706146421/5000000000000) (2408353772617/2500000000000) (2316706146421/2500000000000) (1158353772617/1250000000000) (18792183585567/50000000000000) (18792267179127/50000000000000) cs34_5.1 cs34_5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39393/4096) = (39393/2048) by norm_num] at h
  exact h

theorem cs34_8 : ((-23569655252671/25000000000000) ≤ Real.cos (22867/1024) ∧ Real.cos (22867/1024) ≤ (-47139273095591/50000000000000)) ∧ ((-4167503574263/12500000000000) ≤ Real.sin (22867/1024) ∧ Real.sin (22867/1024) ≤ (-33339762457821/100000000000000)) := by
  have h0 := trig_base (22867/33554432) (99999976778587/100000000000000) (99999976778591/100000000000000) (68148965327/100000000000000) (68148965331/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (22867/33554432) (99999976778587/100000000000000) (99999976778591/100000000000000) (68148965327/100000000000000) (68148965331/100000000000000) (99999953557179/100000000000000) (24999988389297/25000000000000) (49999953557179/50000000000000) (12499988389297/12500000000000) (136297899003/100000000000000) (34074474753/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22867/33554432) = (22867/16777216) by norm_num] at h1
  have h2 := trig_dbl (22867/16777216) (49999953557179/50000000000000) (12499988389297/12500000000000) (136297899003/100000000000000) (34074474753/25000000000000) (49999907114401/50000000000000) (99999814228839/100000000000000) (24999907114401/25000000000000) (49999814228839/50000000000000) (272595544803/100000000000000) (136297772411/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22867/16777216) = (22867/8388608) by norm_num] at h2
  have h3 := trig_dbl (22867/8388608) (24999907114401/25000000000000) (49999814228839/50000000000000) (272595544803/100000000000000) (136297772411/50000000000000) (24999814229147/25000000000000) (99999256916737/100000000000000) (12499814229147/12500000000000) (49999256916737/50000000000000) (545189063989/100000000000000) (545189064029/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22867/8388608) = (22867/4194304) by norm_num] at h3
  have h4 := trig_dbl (22867/4194304) (12499814229147/12500000000000) (49999256916737/50000000000000) (545189063989/100000000000000) (545189064029/100000000000000) (49998513844219/50000000000000) (19999405537807/20000000000000) (24998513844219/25000000000000) (9999405537807/10000000000000) (54518096157/5000000000000) (136295240403/12500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22867/4194304) = (22867/2097152) by norm_num] at h4
  have h5 := trig_dbl (22867/2097152) (24998513844219/25000000000000) (9999405537807/10000000000000) (54518096157/5000000000000) (136295240403/12500000000000) (99988111107137/100000000000000) (49994055554763/50000000000000) (49988111107137/50000000000000) (24994055554763/25000000000000) (436118842093/20000000000000) (109029710533/5000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22867/2097152) = (22867/1048576) by norm_num] at h5
  have h6 := trig_dbl (22867/1048576) (49988111107137/50000000000000) (24994055554763/25000000000000) (436118842093/20000000000000) (109029710533/5000000000000) (49976225041189/50000000000000) (99952450091933/100000000000000) (24976225041189/25000000000000) (49952450091933/50000000000000) (1090037856723/25000000000000) (4360151427491/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22867/1048576) = (22867/524288) by norm_num] at h6
  have h7 := trig_dbl (22867/524288) (24976225041189/25000000000000) (49952450091933/50000000000000) (1090037856723/25000000000000) (4360151427491/100000000000000) (49904945384649/50000000000000) (99809890807483/100000000000000) (24904945384649/25000000000000) (49809890807483/50000000000000) (8712009860137/100000000000000) (8712009863001/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22867/524288) = (22867/262144) by norm_num] at h7
  have h8 := trig_dbl (22867/262144) (24904945384649/25000000000000) (49809890807483/50000000000000) (8712009860137/100000000000000) (8712009863001/100000000000000) (3969640349519/4000000000000) (12405126111267/12500000000000) (1969640349519/2000000000000) (6155126111267/6250000000000) (8678885190289/50000000000000) (2169721299949/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22867/262144) = (22867/131072) by norm_num] at h8
  have h9 := trig_dbl (22867/131072) (1969640349519/2000000000000) (6155126111267/6250000000000) (8678885190289/50000000000000) (2169721299949/12500000000000) (96987077661333/100000000000000) (96987078260739/100000000000000) (46987077661333/50000000000000) (46987078260739/50000000000000) (4273570614909/12500000000000) (3418856506237/10000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22867/131072) = (22867/65536) by norm_num] at h9
  have h10 := trig_dbl (22867/65536) (46987077661333/50000000000000) (46987078260739/50000000000000) (4273570614909/12500000000000) (3418856506237/10000000000000) (17662283737217/20000000000000) (88311420939233/100000000000000) (7662283737217/10000000000000) (38311420939233/50000000000000) (32128415099827/50000000000000) (32128415644159/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22867/65536) = (22867/32768) by norm_num] at h10
  have h11 := trig_dbl (22867/32768) (7662283737217/10000000000000) (38311420939233/50000000000000) (32128415099827/50000000000000) (32128415644159/50000000000000) (2935529603481/5000000000000) (2348423959013/4000000000000) (435529603481/2500000000000) (348423959013/2000000000000) (6154425813049/6250000000000) (49235410234161/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22867/32768) = (22867/16384) by norm_num] at h11
  have h12 := trig_dbl (22867/16384) (435529603481/2500000000000) (348423959013/2000000000000) (6154425813049/6250000000000) (49235410234161/50000000000000) (3034976568133/100000000000000) (1517490690179/50000000000000) (-46965023431867/50000000000000) (-23482509309821/25000000000000) (34309563315333/100000000000000) (2144349569677/6250000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22867/16384) = (22867/8192) by norm_num] at h12
  have h13 := trig_dbl (22867/8192) (-46965023431867/50000000000000) (-23482509309821/25000000000000) (34309563315333/100000000000000) (2144349569677/6250000000000) (22057129739433/25000000000000) (88228537038233/100000000000000) (9557129739433/12500000000000) (38228537038233/50000000000000) (-64454033783037/100000000000000) (-4028373199841/6250000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22867/8192) = (22867/4096) by norm_num] at h13
  have h14 := trig_dbl (22867/4096) (9557129739433/12500000000000) (38228537038233/50000000000000) (-64454033783037/100000000000000) (-4028373199841/6250000000000) (29228393234033/50000000000000) (58456841763343/100000000000000) (4228393234033/25000000000000) (8456841763343/50000000000000) (-19711867341907/20000000000000) (-49279597196461/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22867/4096) = (22867/2048) by norm_num] at h14
  have h15 := trig_dbl (22867/2048) (4228393234033/25000000000000) (8456841763343/50000000000000) (-19711867341907/20000000000000) (-49279597196461/50000000000000) (1430344747329/50000000000000) (2860726904409/100000000000000) (-23569655252671/25000000000000) (-47139273095591/50000000000000) (-4167503574263/12500000000000) (-33339762457821/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22867/2048) = (22867/1024) by norm_num] at h15
  exact h15

theorem cs34_9 : ((6019976380987/6250000000000) ≤ Real.cos (101829/4096) ∧ Real.cos (101829/4096) ≤ (1926393757859/2000000000000)) ∧ ((-26879932205893/100000000000000) ≤ Real.sin (101829/4096) ∧ Real.sin (101829/4096) ≤ (-13439840986881/50000000000000)) := by
  have h0 := trig_base (101829/134217728) (49999985609919/50000000000000) (99999971219843/100000000000000) (1896712747/2500000000000) (18967127471/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (101829/134217728) (49999985609919/50000000000000) (99999971219843/100000000000000) (1896712747/2500000000000) (18967127471/25000000000000) (24999985609921/25000000000000) (19999988487939/20000000000000) (12499985609921/12500000000000) (9999988487939/10000000000000) (151736976089/100000000000000) (75868488049/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(101829/134217728) = (101829/67108864) by norm_num] at h1
  have h2 := trig_dbl (101829/67108864) (12499985609921/12500000000000) (9999988487939/10000000000000) (151736976089/100000000000000) (75868488049/50000000000000) (24999942439717/25000000000000) (99999769758913/100000000000000) (12499942439717/12500000000000) (49999769758913/50000000000000) (1185443761/390625000000) (60694720567/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(101829/67108864) = (101829/33554432) by norm_num] at h2
  have h3 := trig_dbl (101829/33554432) (12499942439717/12500000000000) (49999769758913/50000000000000) (1185443761/390625000000) (60694720567/20000000000000) (12499884879699/12500000000000) (99999079037773/100000000000000) (6249884879699/6250000000000) (49999079037773/50000000000000) (606944410747/100000000000000) (606944410787/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(101829/33554432) = (101829/16777216) by norm_num] at h3
  have h4 := trig_dbl (101829/16777216) (6249884879699/6250000000000) (49999079037773/50000000000000) (606944410747/100000000000000) (606944410787/100000000000000) (49998158092147/50000000000000) (99996316185019/100000000000000) (24998158092147/25000000000000) (49996316185019/50000000000000) (606933231287/50000000000000) (1213866462659/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(101829/16777216) = (101829/8388608) by norm_num] at h4
  have h5 := trig_dbl (101829/8388608) (24998158092147/25000000000000) (49996316185019/50000000000000) (606933231287/50000000000000) (1213866462659/100000000000000) (19997053055999/20000000000000) (6249079080181/6250000000000) (9997053055999/10000000000000) (3124079080181/3125000000000) (1213777029367/50000000000000) (121377702947/5000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(101829/8388608) = (101829/4194304) by norm_num] at h5
  have h6 := trig_dbl (101829/4194304) (9997053055999/10000000000000) (3124079080181/3125000000000) (1213777029367/50000000000000) (121377702947/5000000000000) (49970534902229/50000000000000) (4997053490803/5000000000000) (24970534902229/25000000000000) (2497053490803/2500000000000) (4853677344293/100000000000000) (1213419336247/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(101829/4194304) = (101829/2097152) by norm_num] at h6
  have h7 := trig_dbl (101829/2097152) (24970534902229/25000000000000) (2497053490803/2500000000000) (4853677344293/100000000000000) (1213419336247/25000000000000) (99764418128549/100000000000000) (12470552271863/12500000000000) (49764418128549/50000000000000) (6220552271863/6250000000000) (4847956781193/50000000000000) (9695913566027/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(101829/2097152) = (101829/1048576) by norm_num] at h7
  have h8 := trig_dbl (101829/1048576) (49764418128549/50000000000000) (6220552271863/6250000000000) (4847956781193/50000000000000) (9695913566027/100000000000000) (49529946233461/50000000000000) (99059892651469/100000000000000) (24529946233461/25000000000000) (49059892651469/50000000000000) (19300459866273/100000000000000) (38600919783/200000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(101829/1048576) = (101829/524288) by norm_num] at h8
  have h9 := trig_dbl (101829/524288) (24529946233461/25000000000000) (49059892651469/50000000000000) (19300459866273/100000000000000) (38600919783/200000000000) (48137460977319/50000000000000) (96274922678947/100000000000000) (23137460977319/25000000000000) (46274922678947/50000000000000) (37875139424059/100000000000000) (37875139616039/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(101829/524288) = (101829/262144) by norm_num] at h9
  have h10 := trig_dbl (101829/262144) (23137460977319/25000000000000) (46274922678947/50000000000000) (37875139424059/100000000000000) (37875139616039/100000000000000) (85654736076313/100000000000000) (85654738757701/100000000000000) (35654736076313/50000000000000) (35654738757701/50000000000000) (35053382417387/50000000000000) (35053383143731/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(101829/262144) = (101829/131072) by norm_num] at h10
  have h11 := trig_dbl (101829/131072) (35654736076313/50000000000000) (35654738757701/50000000000000) (35053382417387/50000000000000) (35053383143731/50000000000000) (50850408186861/100000000000000) (50850415835197/100000000000000) (850408186861/50000000000000) (850415835197/50000000000000) (624909549337/625000000000) (99985537485067/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(101829/131072) = (101829/65536) by norm_num] at h11
  have h12 := trig_dbl (101829/65536) (850408186861/50000000000000) (850415835197/50000000000000) (624909549337/625000000000) (99985537485067/100000000000000) (28927763371/100000000000000) (28928283711/100000000000000) (-49971072236629/50000000000000) (-49971071716289/50000000000000) (425142557443/12500000000000) (5314330273/156250000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(101829/65536) = (101829/32768) by norm_num] at h12
  have h13 := trig_dbl (101829/32768) (-49971072236629/50000000000000) (-49971071716289/50000000000000) (425142557443/12500000000000) (5314330273/156250000000) (99884320338979/100000000000000) (1560692537799/1562500000000) (49884320338979/50000000000000) (779442537799/781250000000) (-1699601804553/25000000000000) (-6798345352841/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(101829/32768) = (101829/16384) by norm_num] at h13
  have h14 := trig_dbl (101829/16384) (49884320338979/50000000000000) (779442537799/781250000000) (-1699601804553/25000000000000) (-6798345352841/100000000000000) (49768908313637/50000000000000) (99537824928653/100000000000000) (24768908313637/25000000000000) (49537824928653/50000000000000) (-2713071500879/20000000000000) (-2713046698849/20000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(101829/16384) = (101829/8192) by norm_num] at h14
  have h15 := trig_dbl (101829/8192) (24768908313637/25000000000000) (49537824928653/50000000000000) (-2713071500879/20000000000000) (-2713046698849/20000000000000) (12269976380987/12500000000000) (3926393757859/4000000000000) (6019976380987/6250000000000) (1926393757859/2000000000000) (-26879932205893/100000000000000) (-13439840986881/50000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(101829/8192) = (101829/4096) by norm_num] at h15
  exact h15

theorem cs34_10 : ((-2461677141941/2500000000000) ≤ Real.cos (19661/2048) ∧ Real.cos (19661/2048) ≤ (-12308384083859/12500000000000)) ∧ ((-17442354609081/100000000000000) ≤ Real.sin (19661/2048) ∧ Real.sin (19661/2048) ≤ (-1744227272593/10000000000000)) := by
  have h0 := trig_base (19661/33554432) (12499997854189/12500000000000) (49999991416757/50000000000000) (14648585673/25000000000000) (11718868539/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (19661/33554432) (12499997854189/12500000000000) (49999991416757/50000000000000) (14648585673/25000000000000) (11718868539/20000000000000) (49999982833513/50000000000000) (99999965667031/100000000000000) (24999982833513/25000000000000) (49999965667031/50000000000000) (58594332633/50000000000000) (117188665273/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19661/33554432) = (19661/16777216) by norm_num] at h1
  have h2 := trig_dbl (19661/16777216) (24999982833513/25000000000000) (49999965667031/50000000000000) (58594332633/50000000000000) (117188665273/100000000000000) (99999862668151/100000000000000) (24999965667043/25000000000000) (49999862668151/50000000000000) (12499965667043/12500000000000) (117188584797/50000000000000) (234377169609/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19661/16777216) = (19661/8388608) by norm_num] at h2
  have h3 := trig_dbl (19661/8388608) (49999862668151/50000000000000) (12499965667043/12500000000000) (117188584797/50000000000000) (234377169609/100000000000000) (49999725336679/50000000000000) (99999450673443/100000000000000) (24999725336679/25000000000000) (49999450673443/50000000000000) (468753051689/100000000000000) (468753051721/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19661/8388608) = (19661/4194304) by norm_num] at h3
  have h4 := trig_dbl (19661/4194304) (24999725336679/25000000000000) (49999450673443/50000000000000) (468753051689/100000000000000) (468753051721/100000000000000) (49998901352751/50000000000000) (99997802705843/100000000000000) (24998901352751/25000000000000) (49997802705843/50000000000000) (234373950859/25000000000000) (937495803503/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19661/4194304) = (19661/2097152) by norm_num] at h4
  have h5 := trig_dbl (19661/2097152) (24998901352751/25000000000000) (49997802705843/50000000000000) (234373950859/25000000000000) (937495803503/100000000000000) (24997802753783/25000000000000) (99991211016497/100000000000000) (12497802753783/12500000000000) (49991211016497/50000000000000) (1874909208697/100000000000000) (468727302211/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19661/2097152) = (19661/1048576) by norm_num] at h5
  have h6 := trig_dbl (19661/1048576) (12497802753783/12500000000000) (49991211016497/50000000000000) (1874909208697/100000000000000) (468727302211/25000000000000) (49982423575189/50000000000000) (49982423577919/50000000000000) (24982423575189/25000000000000) (24982423577919/25000000000000) (3749159275447/100000000000000) (937289818961/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19661/1048576) = (19661/524288) by norm_num] at h6
  have h7 := trig_dbl (19661/524288) (24982423575189/25000000000000) (24982423577919/25000000000000) (3749159275447/100000000000000) (937289818961/25000000000000) (3994377521217/4000000000000) (99859438052251/100000000000000) (1994377521217/2000000000000) (49859438052251/50000000000000) (1498609361121/20000000000000) (3746523403609/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19661/524288) = (19661/262144) by norm_num] at h7
  have h8 := trig_dbl (19661/262144) (1994377521217/2000000000000) (49859438052251/50000000000000) (1498609361121/20000000000000) (3746523403609/50000000000000) (99438542428391/100000000000000) (99438542515451/100000000000000) (49438542428391/50000000000000) (49438542515451/50000000000000) (597758564581/4000000000000) (2988792824857/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19661/262144) = (19661/131072) by norm_num] at h8
  have h9 := trig_dbl (19661/131072) (49438542428391/50000000000000) (49438542515451/50000000000000) (597758564581/4000000000000) (2988792824857/20000000000000) (12220847387219/12500000000000) (97766779442083/100000000000000) (5970847387219/6250000000000) (47766779442083/50000000000000) (29552312156971/100000000000000) (14776156114157/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19661/131072) = (19661/65536) by norm_num] at h9
  have h10 := trig_dbl (19661/65536) (5970847387219/6250000000000) (47766779442083/50000000000000) (29552312156971/100000000000000) (14776156114157/50000000000000) (91266607414937/100000000000000) (18253321746149/20000000000000) (41266607414937/50000000000000) (8253321746149/10000000000000) (56464750665193/100000000000000) (28232375604269/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19661/65536) = (19661/32768) by norm_num] at h10
  have h11 := trig_dbl (19661/32768) (41266607414937/50000000000000) (8253321746149/10000000000000) (56464750665193/100000000000000) (28232375604269/50000000000000) (68117315501541/100000000000000) (4257332490341/6250000000000) (18117315501541/50000000000000) (1132332490341/3125000000000) (5825271746207/6250000000000) (1456317997001/1562500000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19661/32768) = (19661/16384) by norm_num] at h11
  have h12 := trig_dbl (19661/16384) (18117315501541/50000000000000) (1132332490341/3125000000000) (5825271746207/6250000000000) (1456317997001/1562500000000) (2625896967859/20000000000000) (13129491135303/100000000000000) (-7374103032141/10000000000000) (-36870508864697/50000000000000) (16886125777319/25000000000000) (13508904421561/20000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19661/16384) = (19661/8192) by norm_num] at h12
  have h13 := trig_dbl (19661/8192) (-7374103032141/10000000000000) (-36870508864697/50000000000000) (16886125777319/25000000000000) (13508904421561/20000000000000) (13594344239417/25000000000000) (6797174441079/12500000000000) (1094344239417/12500000000000) (547174441079/6250000000000) (-1556500828999/1562500000000) (-24904002006521/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19661/8192) = (19661/4096) by norm_num] at h13
  have h14 := trig_dbl (19661/4096) (1094344239417/12500000000000) (547174441079/6250000000000) (-1556500828999/1562500000000) (-24904002006521/25000000000000) (38322858059/5000000000000) (191615916141/25000000000000) (-2461677141941/2500000000000) (-12308384083859/12500000000000) (-17442354609081/100000000000000) (-1744227272593/10000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19661/4096) = (19661/2048) by norm_num] at h14
  exact h14

theorem cs34_11 : ((-11016536874993/12500000000000) ≤ Real.cos (15581/1024) ∧ Real.cos (15581/1024) ≤ (-22033053604941/25000000000000)) ∧ ((47251406409753/100000000000000) ≤ Real.sin (15581/1024) ∧ Real.sin (15581/1024) ≤ (47251620594109/100000000000000)) := by
  have h0 := trig_base (15581/16777216) (49999978437907/50000000000000) (99999956875823/100000000000000) (9286998367/10000000000000) (92869983679/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (15581/16777216) (49999978437907/50000000000000) (99999956875823/100000000000000) (9286998367/10000000000000) (92869983679/100000000000000) (49999956875823/50000000000000) (19999982750333/20000000000000) (24999956875823/25000000000000) (9999982750333/10000000000000) (185739887241/100000000000000) (9286994363/5000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15581/16777216) = (15581/8388608) by norm_num] at h1
  have h2 := trig_dbl (15581/8388608) (24999956875823/25000000000000) (9999982750333/10000000000000) (185739887241/100000000000000) (9286994363/5000000000000) (99999655006881/100000000000000) (49999827503479/50000000000000) (49999655006881/50000000000000) (24999827503479/25000000000000) (371479133691/100000000000000) (37147913373/10000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15581/8388608) = (15581/4194304) by norm_num] at h2
  have h3 := trig_dbl (15581/4194304) (49999655006881/50000000000000) (24999827503479/25000000000000) (371479133691/100000000000000) (37147913373/10000000000000) (24999655008071/25000000000000) (99998620032593/100000000000000) (12499655008071/12500000000000) (49998620032593/50000000000000) (46434571317/6250000000000) (23217285661/3125000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15581/4194304) = (15581/2097152) by norm_num] at h3
  have h4 := trig_dbl (15581/2097152) (12499655008071/12500000000000) (49998620032593/50000000000000) (46434571317/6250000000000) (23217285661/3125000000000) (24998620051327/25000000000000) (19998896041309/20000000000000) (12498620051327/12500000000000) (9998896041309/10000000000000) (148586527209/10000000000000) (74293263613/5000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15581/2097152) = (15581/1048576) by norm_num] at h4
  have h5 := trig_dbl (15581/1048576) (12498620051327/12500000000000) (9998896041309/10000000000000) (148586527209/10000000000000) (74293263613/5000000000000) (99977922039957/100000000000000) (19995584408981/20000000000000) (49977922039957/50000000000000) (9995584408981/10000000000000) (297140247733/10000000000000) (185712654859/6250000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15581/1048576) = (15581/524288) by norm_num] at h5
  have h6 := trig_dbl (15581/524288) (49977922039957/50000000000000) (9995584408981/10000000000000) (297140247733/10000000000000) (185712654859/6250000000000) (312224086429/312500000000) (19982341535413/20000000000000) (155974086429/156250000000) (9982341535413/10000000000000) (5940180854453/100000000000000) (594018085587/10000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15581/524288) = (15581/262144) by norm_num] at h6
  have h7 := trig_dbl (15581/262144) (155974086429/156250000000) (9982341535413/10000000000000) (5940180854453/100000000000000) (594018085587/10000000000000) (99647142450631/100000000000000) (3113973204051/3125000000000) (49647142450631/50000000000000) (1551473204051/1562500000000) (11859382809553/100000000000000) (2964845704271/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15581/262144) = (15581/131072) by norm_num] at h7
  have h8 := trig_dbl (15581/131072) (49647142450631/50000000000000) (1551473204051/1562500000000) (11859382809553/100000000000000) (2964845704271/25000000000000) (98593550140529/100000000000000) (3081048451697/3125000000000) (48593550140529/50000000000000) (1518548451697/1562500000000) (23551378708897/100000000000000) (2355137876133/10000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15581/131072) = (15581/65536) by norm_num] at h8
  have h9 := trig_dbl (15581/65536) (48593550140529/50000000000000) (1518548451697/1562500000000) (23551378708897/100000000000000) (2355137876133/10000000000000) (23613331152601/25000000000000) (472266629151/500000000000) (11113331152601/12500000000000) (222266629151/250000000000) (22888902043387/50000000000000) (9155560896857/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15581/65536) = (15581/32768) by norm_num] at h9
  have h10 := trig_dbl (15581/32768) (11113331152601/12500000000000) (222266629151/250000000000) (22888902043387/50000000000000) (9155560896857/20000000000000) (79043922756717/100000000000000) (39521963547319/50000000000000) (29043922756717/50000000000000) (14521963547319/25000000000000) (81399023400833/100000000000000) (16279805268249/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15581/32768) = (15581/16384) by norm_num] at h10
  have h11 := trig_dbl (15581/16384) (29043922756717/50000000000000) (14521963547319/25000000000000) (81399023400833/100000000000000) (16279805268249/20000000000000) (1349679118557/4000000000000) (16870994021573/50000000000000) (-650320881443/2000000000000) (-8129005978427/25000000000000) (94565877925039/100000000000000) (47282947732593/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15581/16384) = (15581/8192) by norm_num] at h11
  have h12 := trig_dbl (15581/8192) (-650320881443/2000000000000) (-8129005978427/25000000000000) (94565877925039/100000000000000) (47282947732593/50000000000000) (660807381973/6250000000000) (10572931221021/100000000000000) (-2464192618027/3125000000000) (-39427068778979/50000000000000) (-61498176493367/100000000000000) (-61498126960627/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15581/8192) = (15581/4096) by norm_num] at h12
  have h13 := trig_dbl (15581/4096) (-2464192618027/3125000000000) (-39427068778979/50000000000000) (-61498176493367/100000000000000) (-61498126960627/100000000000000) (62179750100093/100000000000000) (12435958289897/20000000000000) (12179750100093/50000000000000) (2435958289897/10000000000000) (484938176291/500000000000) (96987745623729/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15581/4096) = (15581/2048) by norm_num] at h13
  have h14 := trig_dbl (15581/2048) (12179750100093/50000000000000) (2435958289897/10000000000000) (484938176291/500000000000) (96987745623729/100000000000000) (1483463125007/25000000000000) (2966946395059/50000000000000) (-11016536874993/12500000000000) (-22033053604941/25000000000000) (47251406409753/100000000000000) (47251620594109/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15581/2048) = (15581/1024) by norm_num] at h14
  exact h14

theorem cs34_12 : ((46957644003707/50000000000000) ≤ Real.cos (19661/1024) ∧ Real.cos (19661/1024) ≤ (46957669618477/50000000000000)) ∧ ((17174895360493/50000000000000) ≤ Real.sin (19661/1024) ∧ Real.sin (19661/1024) ≤ (8587489128561/25000000000000)) := by
  have h := trig_dbl (19661/2048) (-2461677141941/2500000000000) (-12308384083859/12500000000000) (-17442354609081/100000000000000) (-1744227272593/10000000000000) (96957644003707/100000000000000) (96957669618477/100000000000000) (46957644003707/50000000000000) (46957669618477/50000000000000) (17174895360493/50000000000000) (8587489128561/25000000000000) cs34_10.1 cs34_10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19661/2048) = (19661/1024) by norm_num] at h
  exact h

theorem cs34_13 : ((-47772402745679/50000000000000) ≤ Real.cos (91303/4096) ∧ Real.cos (91303/4096) ≤ (-5971546196001/6250000000000)) ∧ ((-29516168368603/100000000000000) ≤ Real.sin (91303/4096) ∧ Real.sin (91303/4096) ≤ (-7378976469797/25000000000000)) := by
  have h0 := trig_base (91303/134217728) (9999997686229/10000000000000) (49999988431147/50000000000000) (8503253847/12500000000000) (68026030779/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (91303/134217728) (9999997686229/10000000000000) (49999988431147/50000000000000) (8503253847/12500000000000) (68026030779/100000000000000) (19999990744917/20000000000000) (49999976862297/50000000000000) (9999990744917/10000000000000) (24999976862297/25000000000000) (17006503759/12500000000000) (136052030079/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91303/134217728) = (91303/67108864) by norm_num] at h1
  have h2 := trig_dbl (91303/67108864) (9999990744917/10000000000000) (24999976862297/25000000000000) (17006503759/12500000000000) (136052030079/100000000000000) (3999992595937/4000000000000) (49999907449231/50000000000000) (1999992595937/2000000000000) (24999907449231/25000000000000) (272103808309/100000000000000) (68025952081/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91303/67108864) = (91303/33554432) by norm_num] at h2
  have h3 := trig_dbl (91303/33554432) (1999992595937/2000000000000) (24999907449231/25000000000000) (272103808309/100000000000000) (68025952081/25000000000000) (9999925959507/10000000000000) (99999259595219/100000000000000) (4999925959507/5000000000000) (49999259595219/50000000000000) (68025700243/12500000000000) (21768224079/4000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91303/33554432) = (91303/16777216) by norm_num] at h3
  have h4 := trig_dbl (91303/16777216) (4999925959507/5000000000000) (49999259595219/50000000000000) (68025700243/12500000000000) (21768224079/4000000000000) (99997038402207/100000000000000) (24999259600701/25000000000000) (49997038402207/50000000000000) (12499259600701/12500000000000) (1088395086587/100000000000000) (1088395086653/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91303/16777216) = (91303/8388608) by norm_num] at h4
  have h5 := trig_dbl (91303/8388608) (49997038402207/50000000000000) (12499259600701/12500000000000) (1088395086587/100000000000000) (1088395086653/100000000000000) (9998815395967/10000000000000) (99988153962059/100000000000000) (4998815395967/5000000000000) (49988153962059/50000000000000) (1088330618817/50000000000000) (2176661237793/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91303/8388608) = (91303/4194304) by norm_num] at h5
  have h6 := trig_dbl (91303/4194304) (4998815395967/5000000000000) (49988153962059/50000000000000) (1088330618817/50000000000000) (2176661237793/100000000000000) (49976310725913/50000000000000) (99952621461381/100000000000000) (24976310725913/25000000000000) (49952621461381/50000000000000) (870458216519/20000000000000) (2176145541561/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91303/4194304) = (91303/2097152) by norm_num] at h6
  have h7 := trig_dbl (91303/2097152) (24976310725913/25000000000000) (49952621461381/50000000000000) (870458216519/20000000000000) (2176145541561/50000000000000) (99810575596377/100000000000000) (99810575634561/100000000000000) (49810575596377/50000000000000) (49810575634561/50000000000000) (8696333955881/100000000000000) (4348166979299/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91303/2097152) = (91303/1048576) by norm_num] at h7
  have h8 := trig_dbl (91303/1048576) (49810575596377/50000000000000) (49810575634561/50000000000000) (8696333955881/100000000000000) (4348166979299/50000000000000) (19848747529939/20000000000000) (99243737801853/100000000000000) (9848747529939/10000000000000) (49243737801853/50000000000000) (1732677599683/10000000000000) (8663388007763/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91303/1048576) = (91303/524288) by norm_num] at h8
  have h9 := trig_dbl (91303/524288) (9848747529939/10000000000000) (49243737801853/50000000000000) (1732677599683/10000000000000) (8663388007763/50000000000000) (96997827908479/100000000000000) (48498914253953/50000000000000) (46997827908479/50000000000000) (23498914253953/25000000000000) (34129408460117/100000000000000) (42661760753/125000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91303/524288) = (91303/262144) by norm_num] at h9
  have h10 := trig_dbl (91303/262144) (46997827908479/50000000000000) (23498914253953/25000000000000) (34129408460117/100000000000000) (42661760753/125000000000) (441759165623/500000000000) (44175917689171/50000000000000) (191759165623/250000000000) (19175917689171/25000000000000) (6416032261707/10000000000000) (32080161851437/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91303/262144) = (91303/131072) by norm_num] at h10
  have h11 := trig_dbl (91303/131072) (191759165623/250000000000) (19175917689171/25000000000000) (6416032261707/10000000000000) (32080161851437/50000000000000) (29417262080343/50000000000000) (29417265537749/50000000000000) (4417262080343/25000000000000) (4417265537749/25000000000000) (49213319724607/50000000000000) (98426646898951/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91303/131072) = (91303/65536) by norm_num] at h11
  have h12 := trig_dbl (91303/65536) (4417262080343/25000000000000) (4417265537749/25000000000000) (49213319724607/50000000000000) (98426646898951/100000000000000) (3121952685829/100000000000000) (1560978786479/50000000000000) (-46878047314171/50000000000000) (-23439021213521/25000000000000) (2173881310673/6250000000000) (6956426165487/20000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91303/65536) = (91303/32768) by norm_num] at h12
  have h13 := trig_dbl (91303/32768) (-46878047314171/50000000000000) (-23439021213521/25000000000000) (2173881310673/6250000000000) (6956426165487/20000000000000) (87902034471661/100000000000000) (87902052799587/100000000000000) (37902034471661/50000000000000) (37902052799587/50000000000000) (-8152591873081/12500000000000) (-16305168050093/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91303/32768) = (91303/16384) by norm_num] at h13
  have h14 := trig_dbl (91303/16384) (37902034471661/50000000000000) (37902052799587/50000000000000) (-8152591873081/12500000000000) (-16305168050093/25000000000000) (57462568683639/100000000000000) (14365656064227/25000000000000) (7462568683639/50000000000000) (1865656064227/12500000000000) (-308999967627/312500000000) (-12359980830017/12500000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91303/16384) = (91303/8192) by norm_num] at h14
  have h15 := trig_dbl (91303/8192) (7462568683639/50000000000000) (1865656064227/12500000000000) (-308999967627/312500000000) (-12359980830017/12500000000000) (2227597254321/100000000000000) (278453803999/12500000000000) (-47772402745679/50000000000000) (-5971546196001/6250000000000) (-29516168368603/100000000000000) (-7378976469797/25000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91303/8192) = (91303/4096) by norm_num] at h15
  exact h15

theorem cs34_14 : ((23755744276327/25000000000000) ≤ Real.cos (50823/2048) ∧ Real.cos (50823/2048) ≤ (1900460800351/2000000000000)) ∧ ((-31155003940833/100000000000000) ≤ Real.sin (50823/2048) ∧ Real.sin (50823/2048) ≤ (-15577398175019/50000000000000)) := by
  have h0 := trig_base (50823/67108864) (99999971323189/100000000000000) (99999971323193/100000000000000) (37866082147/50000000000000) (75732164299/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (50823/67108864) (99999971323189/100000000000000) (99999971323193/100000000000000) (37866082147/50000000000000) (75732164299/100000000000000) (49999971323193/50000000000000) (19999988529279/20000000000000) (24999971323193/25000000000000) (9999988529279/10000000000000) (4733258911/3125000000000) (151464285163/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50823/67108864) = (50823/33554432) by norm_num] at h1
  have h2 := trig_dbl (50823/33554432) (24999971323193/25000000000000) (9999988529279/10000000000000) (4733258911/3125000000000) (151464285163/100000000000000) (3999990823427/4000000000000) (6249985661607/6250000000000) (1999990823427/2000000000000) (3124985661607/3125000000000) (302928222823/100000000000000) (151464111423/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50823/33554432) = (50823/16777216) by norm_num] at h2
  have h3 := trig_dbl (50823/16777216) (1999990823427/2000000000000) (3124985661607/3125000000000) (302928222823/100000000000000) (151464111423/50000000000000) (19999816468961/20000000000000) (49999541172477/50000000000000) (9999816468961/10000000000000) (24999541172477/25000000000000) (605853665803/100000000000000) (12117073317/2000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50823/16777216) = (50823/8388608) by norm_num] at h3
  have h4 := trig_dbl (50823/8388608) (9999816468961/10000000000000) (24999541172477/25000000000000) (605853665803/100000000000000) (12117073317/2000000000000) (99996329412903/100000000000000) (199992658827/200000000000) (49996329412903/50000000000000) (99992658827/100000000000) (242337018603/20000000000000) (605842546557/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50823/8388608) = (50823/4194304) by norm_num] at h4
  have h5 := trig_dbl (50823/4194304) (49996329412903/50000000000000) (99992658827/100000000000) (242337018603/20000000000000) (605842546557/50000000000000) (4999265909527/5000000000000) (99985318192929/100000000000000) (2499265909527/2500000000000) (49985318192929/50000000000000) (2423192282203/100000000000000) (2423192282431/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50823/4194304) = (50823/2097152) by norm_num] at h5
  have h6 := trig_dbl (50823/2097152) (2499265909527/2500000000000) (49985318192929/50000000000000) (2423192282203/100000000000000) (2423192282431/100000000000000) (99941281384381/100000000000000) (19988256278787/20000000000000) (49941281384381/50000000000000) (9988256278787/10000000000000) (4844961490511/100000000000000) (4844961491199/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50823/2097152) = (50823/1048576) by norm_num] at h6
  have h7 := trig_dbl (50823/1048576) (49941281384381/50000000000000) (9988256278787/10000000000000) (4844961490511/100000000000000) (4844961491199/100000000000000) (24941315863139/25000000000000) (12470657936341/12500000000000) (12441315863139/12500000000000) (6220657936341/6250000000000) (9678543403763/100000000000000) (967854340699/10000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50823/1048576) = (50823/524288) by norm_num] at h7
  have h8 := trig_dbl (50823/524288) (12441315863139/12500000000000) (6220657936341/6250000000000) (9678543403763/100000000000000) (967854340699/10000000000000) (24765814465023/25000000000000) (3095726812877/3125000000000) (12265814465023/12500000000000) (1533226812877/1562500000000) (1926621049301/10000000000000) (19266210514213/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50823/524288) = (50823/262144) by norm_num] at h8
  have h9 := trig_dbl (50823/262144) (12265814465023/12500000000000) (1533226812877/1562500000000) (1926621049301/10000000000000) (19266210514213/100000000000000) (19257626174767/20000000000000) (19257626294067/20000000000000) (9257626174767/10000000000000) (9257626294067/10000000000000) (18905261068107/50000000000000) (37810522294943/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50823/262144) = (50823/131072) by norm_num] at h9
  have h10 := trig_dbl (50823/131072) (9257626174767/10000000000000) (9257626294067/10000000000000) (18905261068107/50000000000000) (37810522294943/100000000000000) (85703642391731/100000000000000) (85703644600601/100000000000000) (35703642391731/50000000000000) (35703644600601/50000000000000) (17501783970491/25000000000000) (14001427415603/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50823/131072) = (50823/65536) by norm_num] at h10
  have h11 := trig_dbl (50823/65536) (35703642391731/50000000000000) (35703644600601/50000000000000) (17501783970491/25000000000000) (14001427415603/20000000000000) (6373750400183/12500000000000) (50990009510641/100000000000000) (123750400183/6250000000000) (990009510641/50000000000000) (49990194887979/50000000000000) (99980397669561/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50823/65536) = (50823/32768) by norm_num] at h11
  have h12 := trig_dbl (50823/32768) (123750400183/6250000000000) (990009510641/50000000000000) (49990194887979/50000000000000) (99980397669561/100000000000000) (9801063389/25000000000000) (39204753247/100000000000000) (-12490198936611/12500000000000) (-49960795246753/50000000000000) (494904529809/12500000000000) (1979630891411/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50823/32768) = (50823/16384) by norm_num] at h12
  have h13 := trig_dbl (50823/16384) (-12490198936611/12500000000000) (-49960795246753/50000000000000) (494904529809/12500000000000) (1979630891411/50000000000000) (99843242467519/100000000000000) (24960811116179/25000000000000) (49843242467519/50000000000000) (12460811116179/12500000000000) (-7912314769531/100000000000000) (-989032955219/12500000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50823/16384) = (50823/8192) by norm_num] at h13
  have h14 := trig_dbl (50823/8192) (49843242467519/50000000000000) (12460811116179/12500000000000) (-7912314769531/100000000000000) (-989032955219/12500000000000) (19874790557407/20000000000000) (49686980375389/50000000000000) (9874790557407/10000000000000) (24686980375389/25000000000000) (-15775017573581/100000000000000) (-15774915006511/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50823/8192) = (50823/4096) by norm_num] at h14
  have h15 := trig_dbl (50823/4096) (9874790557407/10000000000000) (24686980375389/25000000000000) (-15775017573581/100000000000000) (-15774915006511/100000000000000) (48755744276327/50000000000000) (3900460800351/4000000000000) (23755744276327/25000000000000) (1900460800351/2000000000000) (-31155003940833/100000000000000) (-15577398175019/50000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(50823/4096) = (50823/2048) by norm_num] at h15
  exact h15

theorem rcband_34_b0 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (33/64)) (h3 : (69/5) ≤ s.im) (h4 : s.im ≤ (277/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (33/64) (69/5) (277/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 33 (139897967/200000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (69/5) (277/20) (39251/4096) (3466516747/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39251/4096) _ _ _ _ (3466516747/200000000000) cs34_0.1 cs34_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (472877/500000) (162287/500000) 2 (s.re - 1) s.im s.re s.im (139897967/200000000) (707106783/1000000000) _ _ _ _ (20031221/5000000) (645960049/160000000) (2113379317/160000000) (132609799/10000000) (-2028473637497/500000000000) (-2316195723109/1000000000000) (-1126623160747/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 33 (567524157/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (69/5) (277/20) (62211/4096) (1101911231/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62211/4096) _ _ _ _ (1101911231/40000000000) cs34_1.1 cs34_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (472877/500000) (162287/500000) 3 (s.re - 1) s.im s.re s.im (567524157/1000000000) (577350271/1000000000) _ _ _ _ (20031221/5000000) (645960049/160000000) (2113379317/160000000) (132609799/10000000) (-72307258339/20000000000) (3098064322359/500000000000) (732323447033/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 32 33 (48928603/100000000) (500000001/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (69/5) (277/20) (39251/2048) (3466516747/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39251/2048) _ _ _ _ (3466516747/100000000000) cs34_2.1 cs34_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (472877/500000) (162287/500000) 4 (s.re - 1) s.im s.re s.im (48928603/100000000) (500000001/1000000000) _ _ _ _ (20031221/5000000) (645960049/160000000) (2113379317/160000000) (132609799/10000000) (3669036454111/1000000000000) (3646560606031/1000000000000) (894854860659/250000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 32 33 (87221507/200000000) (447213597/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (69/5) (277/20) (45569/2048) (4024509841/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (45569/2048) _ _ _ _ (4024509841/100000000000) cs34_3.1 cs34_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (472877/500000) (162287/500000) 5 (s.re - 1) s.im s.re s.im (87221507/200000000) (447213597/1000000000) _ _ _ _ (20031221/5000000) (645960049/160000000) (2113379317/160000000) (132609799/10000000) (-812944599633/200000000000) (-1967194498917/500000000000) (-3577311648537/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 32 33 (396977379/1000000000) (102062073/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (69/5) (277/20) (50731/2048) (2243628149/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (50731/2048) _ _ _ _ (2243628149/50000000000) cs34_4.1 cs34_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (472877/500000) (162287/500000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (396977379/1000000000) (102062073/250000000) _ _ _ _ (5154683111597/1000000000000) (51903002687/10000000000) (5516490488101/1000000000000) (694323580153/125000000000) (2294885172171/500000000000) (-443011973/200000000) (942706341973/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (472877/500000) (162287/500000) (38184251743/20000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (1/2) (33/64) (277/20) (102062073/250000000) (38184251743/20000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b1 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (33/64)) (h3 : (277/20) ≤ s.im) (h4 : s.im ≤ (139/10)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (33/64) (277/20) (139/10) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 33 (139897967/200000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (277/20) (139/10) (39393/4096) (1734319347/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39393/4096) _ _ _ _ (1734319347/100000000000) cs34_5.1 cs34_5.2 hx2.1 hx2.2
  have t2 := tproj_lb (237997/250000) (152903/500000) 2 (s.re - 1) s.im s.re s.im (139897967/200000000) (707106783/1000000000) _ _ _ _ (37594191/10000000) (303166737/80000000) (2133305373/160000000) (66927681/5000000) (-1892599483161/500000000000) (-2795007539981/1000000000000) (-1163227163537/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 33 (567524157/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (277/20) (139/10) (15609/1024) (137733773/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (15609/1024) _ _ _ _ (137733773/5000000000) cs34_6.1 cs34_6.2 hx3.1 hx3.2
  have t3 := tproj_lb (237997/250000) (152903/500000) 3 (s.re - 1) s.im s.re s.im (567524157/1000000000) (577350271/1000000000) _ _ _ _ (37594191/10000000) (303166737/80000000) (2133305373/160000000) (66927681/5000000) (-218246649841/62500000000) (350574555141/62500000000) (1201588526447/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 32 33 (48928603/100000000) (500000001/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (277/20) (139/10) (39393/2048) (1734319347/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39393/2048) _ _ _ _ (1734319347/50000000000) cs34_7.1 cs34_7.2 hx4.1 hx4.2
  have t4 := tproj_lb (237997/250000) (152903/500000) 4 (s.re - 1) s.im s.re s.im (48928603/100000000) (500000001/1000000000) _ _ _ _ (37594191/10000000) (303166737/80000000) (2133305373/160000000) (66927681/5000000) (838346767201/250000000000) (1137176044751/250000000000) (3866382855337/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 32 33 (87221507/200000000) (447213597/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (277/20) (139/10) (22867/1024) (4033960907/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (22867/1024) _ _ _ _ (4033960907/100000000000) cs34_8.1 cs34_8.2 hx5.1 hx5.2
  have t5 := tproj_lb (237997/250000) (152903/500000) 5 (s.re - 1) s.im s.re s.im (87221507/200000000) (447213597/1000000000) _ _ _ _ (37594191/10000000) (303166737/80000000) (2133305373/160000000) (66927681/5000000) (-1862819041627/500000000000) (-1000541778811/200000000000) (-3903435447587/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 32 33 (396977379/1000000000) (102062073/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (277/20) (139/10) (101829/4096) (8972185419/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (101829/4096) _ _ _ _ (8972185419/200000000000) cs34_9.1 cs34_9.2 hx6.1 hx6.2
  have t6 := tproj_lb (237997/250000) (152903/500000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (396977379/1000000000) (102062073/250000000) _ _ _ _ (2516849341111/500000000000) (1267243747987/250000000000) (1411883212501/250000000000) (142133979079/25000000000) (924524631711/200000000000) (-1783271171647/1000000000000) (1127158509821/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (237997/250000) (152903/500000) (139820488987/100000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (1/2) (33/64) (139/10) (102062073/250000000) (139820488987/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b2 (s : ℂ) (h1 : (33/64) ≤ s.re) (h2 : s.re ≤ (17/32)) (h3 : (69/5) ≤ s.im) (h4 : s.im ≤ (277/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (33/64) (17/32) (69/5) (277/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 33 34 (691954939/1000000000) (349744919/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (69/5) (277/20) (39251/4096) (3466516747/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39251/4096) _ _ _ _ (3466516747/200000000000) cs34_0.1 cs34_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (29053/31250) (73611/200000) 2 (s.re - 1) s.im s.re s.im (691954939/1000000000) (349744919/500000000) _ _ _ _ (370307/80000) (18647067/4000000) (2080372893/160000000) (4177461197/320000000) (-4684510614511/1000000000000) (-228014300011/100000000000) (-2435852214309/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 33 34 (557865279/1000000000) (1773513/3125000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (69/5) (277/20) (62211/4096) (1101911231/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62211/4096) _ _ _ _ (1101911231/40000000000) cs34_1.1 cs34_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (29053/31250) (73611/200000) 3 (s.re - 1) s.im s.re s.im (557865279/1000000000) (1773513/3125000) _ _ _ _ (370307/80000) (18647067/4000000) (2080372893/160000000) (4177461197/320000000) (-2087309103591/500000000000) (1524839621823/250000000000) (536872886683/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 33 34 (478801639/1000000000) (489286033/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (69/5) (277/20) (39251/2048) (3466516747/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39251/2048) _ _ _ _ (3466516747/100000000000) cs34_2.1 cs34_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (29053/31250) (73611/200000) 4 (s.re - 1) s.im s.re s.im (478801639/1000000000) (489286033/1000000000) _ _ _ _ (370307/80000) (18647067/4000000) (2080372893/160000000) (4177461197/320000000) (169569029543/40000000000) (3589609199089/1000000000000) (3748458999613/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 33 34 (212638641/500000000) (218053769/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (69/5) (277/20) (45569/2048) (4024509841/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (45569/2048) _ _ _ _ (4024509841/100000000000) cs34_3.1 cs34_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (29053/31250) (73611/200000) 5 (s.re - 1) s.im s.re s.im (212638641/500000000) (218053769/500000000) _ _ _ _ (370307/80000) (18647067/4000000) (2080372893/160000000) (4177461197/320000000) (-4693489153117/1000000000000) (-1936574151229/500000000000) (-373597516969/100000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 33 34 (96504409/250000000) (198488691/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (69/5) (277/20) (50731/2048) (2243628149/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (50731/2048) _ _ _ _ (2243628149/50000000000) cs34_4.1 cs34_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (29053/31250) (73611/200000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (96504409/250000000) (198488691/500000000) _ _ _ _ (541467691299/100000000000) (1090244584099/200000000000) (659147779247/125000000000) (1327994954489/250000000000) (2410635433973/500000000000) (-2118312274489/1000000000000) (260847421613/250000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (29053/31250) (73611/200000) (1886752361123/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (33/64) (17/32) (277/20) (198488691/500000000) (1886752361123/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b3 (s : ℂ) (h1 : (33/64) ≤ s.re) (h2 : s.re ≤ (17/32)) (h3 : (277/20) ≤ s.im) (h4 : s.im ≤ (139/10)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (33/64) (17/32) (277/20) (139/10) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 33 34 (691954939/1000000000) (349744919/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (277/20) (139/10) (39393/4096) (1734319347/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39393/4096) _ _ _ _ (1734319347/100000000000) cs34_5.1 cs34_5.2 hx2.1 hx2.2
  have t2 := tproj_lb (116691/125000) (14329/40000) 2 (s.re - 1) s.im s.re s.im (691954939/1000000000) (349744919/500000000) _ _ _ _ (36073909/8000000) (3633389/800000) (2095564923/160000000) (4207857419/320000000) (-4536480625527/1000000000000) (-27457326507/10000000000) (-509383418487/100000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 33 34 (557865279/1000000000) (1773513/3125000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (277/20) (139/10) (15609/1024) (137733773/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (15609/1024) _ _ _ _ (137733773/5000000000) cs34_6.1 cs34_6.2 hx3.1 hx3.2
  have t3 := tproj_lb (116691/125000) (14329/40000) 3 (s.re - 1) s.im s.re s.im (557865279/1000000000) (1773513/3125000) _ _ _ _ (36073909/8000000) (3633389/800000) (2095564923/160000000) (4207857419/320000000) (-209251182281/50000000000) (5509960270651/1000000000000) (36956806999/50000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 33 34 (478801639/1000000000) (489286033/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (277/20) (139/10) (39393/2048) (1734319347/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39393/2048) _ _ _ _ (1734319347/50000000000) cs34_7.1 cs34_7.2 hx4.1 hx4.2
  have t4 := tproj_lb (116691/125000) (14329/40000) 4 (s.re - 1) s.im s.re s.im (478801639/1000000000) (489286033/1000000000) _ _ _ _ (36073909/8000000) (3633389/800000) (2095564923/160000000) (4207857419/320000000) (804444627907/200000000000) (2234116372477/500000000000) (81304883867/20000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 33 34 (212638641/500000000) (218053769/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (277/20) (139/10) (22867/1024) (4033960907/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (22867/1024) _ _ _ _ (4033960907/100000000000) cs34_8.1 cs34_8.2 hx5.1 hx5.2
  have t5 := tproj_lb (116691/125000) (14329/40000) 5 (s.re - 1) s.im s.re s.im (212638641/500000000) (218053769/500000000) _ _ _ _ (36073909/8000000) (3633389/800000) (2095564923/160000000) (4207857419/320000000) (-4465098171267/1000000000000) (-2457256546873/500000000000) (-2045259588091/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 33 34 (96504409/250000000) (198488691/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (277/20) (139/10) (101829/4096) (8972185419/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (101829/4096) _ _ _ _ (8972185419/200000000000) cs34_9.1 cs34_9.2 hx6.1 hx6.2
  have t6 := tproj_lb (116691/125000) (14329/40000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (96504409/250000000) (198488691/500000000) _ _ _ _ (2674802998541/500000000000) (107720462177/20000000000) (5360524607581/1000000000000) (5399220599031/1000000000000) (4912731995381/1000000000000) (-169352087833/100000000000) (310668066297/250000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (116691/125000) (14329/40000) (685968931233/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (33/64) (17/32) (139/10) (198488691/500000000) (685968931233/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b4 (s : ℂ) (h1 : (17/32) ≤ s.re) (h2 : s.re ≤ (35/64)) (h3 : (69/5) ≤ s.im) (h4 : s.im ≤ (277/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (17/32) (35/64) (69/5) (277/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 34 35 (68450121/100000000) (345977471/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (69/5) (277/20) (39251/4096) (3466516747/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39251/4096) _ _ _ _ (3466516747/200000000000) cs34_0.1 cs34_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (182347/200000) (205267/500000) 2 (s.re - 1) s.im s.re s.im (68450121/100000000) (345977471/500000000) _ _ _ _ (838078947/160000000) (1687285113/320000000) (408574919/32000000) (205119481/16000000) (-2649245395253/500000000000) (-559791852913/250000000000) (-5215719844091/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 34 35 (548370789/1000000000) (278932641/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (69/5) (277/20) (62211/4096) (1101911231/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62211/4096) _ _ _ _ (1101911231/40000000000) cs34_1.1 cs34_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (182347/200000) (205267/500000) 3 (s.re - 1) s.im s.re s.im (548370789/1000000000) (278932641/500000000) _ _ _ _ (838078947/160000000) (1687285113/320000000) (408574919/32000000) (205119481/16000000) (-36888818853/7812500000) (5989418791897/1000000000000) (347571109501/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 34 35 (468541907/1000000000) (239400821/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (69/5) (277/20) (39251/2048) (3466516747/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39251/2048) _ _ _ _ (3466516747/100000000000) cs34_2.1 cs34_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (182347/200000) (205267/500000) 4 (s.re - 1) s.im s.re s.im (468541907/1000000000) (239400821/500000000) _ _ _ _ (838078947/160000000) (1687285113/320000000) (408574919/32000000) (205119481/16000000) (4797108673453/1000000000000) (3524907223831/1000000000000) (3899213198597/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 34 35 (414715987/1000000000) (85055457/200000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (69/5) (277/20) (45569/2048) (4024509841/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (45569/2048) _ _ _ _ (4024509841/100000000000) cs34_3.1 cs34_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (182347/200000) (205267/500000) 5 (s.re - 1) s.im s.re s.im (414715987/1000000000) (85055457/200000000) _ _ _ _ (838078947/160000000) (1687285113/320000000) (408574919/32000000) (205119481/16000000) (-5308646110459/1000000000000) (-3803545417521/1000000000000) (-193760403671/50000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 34 35 (375360469/1000000000) (386017639/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (69/5) (277/20) (50731/2048) (2243628149/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (50731/2048) _ _ _ _ (2243628149/50000000000) cs34_4.1 cs34_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (182347/200000) (205267/500000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (375360469/1000000000) (386017639/1000000000) _ _ _ _ (2831062765477/500000000000) (2849759750883/500000000000) (501897630167/100000000000) (5058387027319/1000000000000) (5041601061653/1000000000000) (-2017184495481/1000000000000) (1135246420729/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (182347/200000) (205267/500000) (1876667339567/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (17/32) (35/64) (277/20) (386017639/1000000000) (1876667339567/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b5 (s : ℂ) (h1 : (17/32) ≤ s.re) (h2 : s.re ≤ (35/64)) (h3 : (277/20) ≤ s.im) (h4 : s.im ≤ (139/10)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (17/32) (35/64) (277/20) (139/10) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 34 35 (68450121/100000000) (345977471/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (277/20) (139/10) (39393/4096) (1734319347/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39393/4096) _ _ _ _ (1734319347/100000000000) cs34_5.1 cs34_5.2 hx2.1 hx2.2
  have t2 := tproj_lb (182469/200000) (409177/1000000) 2 (s.re - 1) s.im s.re s.im (68450121/100000000) (345977471/500000000) _ _ _ _ (838310357/160000000) (1687729271/320000000) (820568741/64000000) (411948711/32000000) (-263402540267/50000000000) (-672017201141/250000000000) (-5505276283217/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 34 35 (548370789/1000000000) (278932641/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (277/20) (139/10) (15609/1024) (137733773/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (15609/1024) _ _ _ _ (137733773/5000000000) cs34_6.1 cs34_6.2 hx3.1 hx3.2
  have t3 := tproj_lb (182469/200000) (409177/1000000) 3 (s.re - 1) s.im s.re s.im (548370789/1000000000) (278932641/500000000) _ _ _ _ (838310357/160000000) (1687729271/320000000) (820568741/64000000) (411948711/32000000) (-4859916531467/1000000000000) (1348473242413/250000000000) (146408540357/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 34 35 (468541907/1000000000) (239400821/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (277/20) (139/10) (39393/2048) (1734319347/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39393/2048) _ _ _ _ (1734319347/50000000000) cs34_7.1 cs34_7.2 hx4.1 hx4.2
  have t4 := tproj_lb (182469/200000) (409177/1000000) 4 (s.re - 1) s.im s.re s.im (468541907/1000000000) (239400821/500000000) _ _ _ _ (838310357/160000000) (1687729271/320000000) (820568741/64000000) (411948711/32000000) (292097478613/62500000000) (1093527357999/250000000000) (4239212129241/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 34 35 (414715987/1000000000) (85055457/200000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (277/20) (139/10) (22867/1024) (4033960907/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (22867/1024) _ _ _ _ (4033960907/100000000000) cs34_8.1 cs34_8.2 hx5.1 hx5.2
  have t5 := tproj_lb (182469/200000) (409177/1000000) 5 (s.re - 1) s.im s.re s.im (414715987/1000000000) (85055457/200000000) _ _ _ _ (838310357/160000000) (1687729271/320000000) (820568741/64000000) (411948711/32000000) (-1037031388813/200000000000) (-1202825531243/250000000000) (-2125633486247/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 34 35 (375360469/1000000000) (386017639/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (277/20) (139/10) (101829/4096) (8972185419/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (101829/4096) _ _ _ _ (8972185419/200000000000) cs34_9.1 cs34_9.2 hx6.1 hx6.2
  have t6 := tproj_lb (182469/200000) (409177/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (375360469/1000000000) (386017639/1000000000) _ _ _ _ (2823650634913/500000000000) (5684741825243/1000000000000) (632267277283/125000000000) (2548789710321/500000000000) (2593058035579/500000000000) (-1598908031161/1000000000000) (1346496092293/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (182469/200000) (409177/1000000) (1361421777787/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (17/32) (35/64) (139/10) (386017639/1000000000) (1361421777787/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b6 (s : ℂ) (h1 : (35/64) ≤ s.re) (h2 : s.re ≤ (9/16)) (h3 : (69/5) ≤ s.im) (h4 : s.im ≤ (277/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (35/64) (9/16) (69/5) (277/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 35 36 (169281943/250000000) (684501213/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (69/5) (277/20) (39251/4096) (3466516747/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39251/4096) _ _ _ _ (3466516747/200000000000) cs34_0.1 cs34_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (892043/1000000) (28233/62500) 2 (s.re - 1) s.im s.re s.im (169281943/250000000) (684501213/1000000000) _ _ _ _ (1865484613/320000000) (469293119/80000000) (31269561/2500000) (3924839/312500) (-1178956774957/200000000000) (-2193670844657/1000000000000) (-2768278533377/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 35 36 (539037889/1000000000) (68546349/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (69/5) (277/20) (62211/4096) (1101911231/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62211/4096) _ _ _ _ (1101911231/40000000000) cs34_1.1 cs34_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (892043/1000000) (28233/62500) 3 (s.re - 1) s.im s.re s.im (539037889/1000000000) (68546349/125000000) _ _ _ _ (1865484613/320000000) (469293119/80000000) (31269561/2500000) (3924839/312500) (-5253157504831/1000000000000) (5867386960743/1000000000000) (82773237319/250000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 35 36 (22925101/50000000) (46854191/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (69/5) (277/20) (39251/2048) (3466516747/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39251/2048) _ _ _ _ (3466516747/100000000000) cs34_2.1 cs34_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (892043/1000000) (28233/62500) 4 (s.re - 1) s.im s.re s.im (22925101/50000000) (46854191/100000000) _ _ _ _ (1865484613/320000000) (469293119/80000000) (31269561/2500000) (3924839/312500) (533895550607/100000000000) (3453088755609/1000000000000) (4031170053909/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 35 36 (40441697/100000000) (41471599/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (69/5) (277/20) (45569/2048) (4024509841/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (45569/2048) _ _ _ _ (4024509841/100000000000) cs34_3.1 cs34_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (892043/1000000) (28233/62500) 5 (s.re - 1) s.im s.re s.im (40441697/100000000) (41471599/100000000) _ _ _ _ (1865484613/320000000) (469293119/80000000) (31269561/2500000) (3924839/312500) (-590608207623/100000000000) (-1863131502657/500000000000) (-798937505303/200000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 35 36 (14599901/40000000) (46920059/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (69/5) (277/20) (50731/2048) (2243628149/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (50731/2048) _ _ _ _ (2243628149/50000000000) cs34_4.1 cs34_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (892043/1000000) (28233/62500) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (14599901/40000000) (46920059/125000000) _ _ _ _ (1473885586807/250000000000) (5933699146153/1000000000000) (4755937649843/1000000000000) (2397936388593/500000000000) (1312359307221/250000000000) (-956249507619/500000000000) (608987094529/500000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (892043/1000000) (28233/62500) (1878632014599/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (35/64) (9/16) (277/20) (46920059/125000000) (1878632014599/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b7 (s : ℂ) (h1 : (35/64) ≤ s.re) (h2 : s.re ≤ (9/16)) (h3 : (277/20) ≤ s.im) (h4 : s.im ≤ (139/10)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (35/64) (9/16) (277/20) (139/10) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 35 36 (169281943/250000000) (684501213/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (277/20) (139/10) (39393/4096) (1734319347/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39393/4096) _ _ _ _ (1734319347/100000000000) cs34_5.1 cs34_5.2 hx2.1 hx2.2
  have t2 := tproj_lb (444369/500000) (91639/200000) 2 (s.re - 1) s.im s.re s.im (169281943/250000000) (684501213/1000000000) _ _ _ _ (190185323/32000000) (47840701/8000000) (1000758529/80000000) (4019544899/320000000) (-373322972709/62500000000) (-2622854001731/1000000000000) (-1470996797067/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 35 36 (539037889/1000000000) (68546349/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (277/20) (139/10) (15609/1024) (137733773/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (15609/1024) _ _ _ _ (137733773/5000000000) cs34_6.1 cs34_6.2 hx3.1 hx3.2
  have t3 := tproj_lb (444369/500000) (91639/200000) 3 (s.re - 1) s.im s.re s.im (539037889/1000000000) (68546349/125000000) _ _ _ _ (190185323/32000000) (47840701/8000000) (1000758529/80000000) (4019544899/320000000) (-688800679297/125000000000) (5262676116387/1000000000000) (-33961880577/250000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 35 36 (22925101/50000000) (46854191/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (277/20) (139/10) (39393/2048) (1734319347/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39393/2048) _ _ _ _ (1734319347/50000000000) cs34_7.1 cs34_7.2 hx4.1 hx4.2
  have t4 := tproj_lb (444369/500000) (91639/200000) 4 (s.re - 1) s.im s.re s.im (22925101/50000000) (46854191/100000000) _ _ _ _ (190185323/32000000) (47840701/8000000) (1000758529/80000000) (4019544899/320000000) (165668516599/31250000000) (4267700780817/1000000000000) (4387448613113/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 35 36 (40441697/100000000) (41471599/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (277/20) (139/10) (22867/1024) (4033960907/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (22867/1024) _ _ _ _ (4033960907/100000000000) cs34_8.1 cs34_8.2 hx5.1 hx5.2
  have t5 := tproj_lb (444369/500000) (91639/200000) 5 (s.re - 1) s.im s.re s.im (40441697/100000000) (41471599/100000000) _ _ _ _ (190185323/32000000) (47840701/8000000) (1000758529/80000000) (4019544899/320000000) (-2939589272539/500000000000) (-2347287950851/500000000000) (-2192552521707/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 35 36 (14599901/40000000) (46920059/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (277/20) (139/10) (101829/4096) (8972185419/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (101829/4096) _ _ _ _ (8972185419/200000000000) cs34_9.1 cs34_9.2 hx6.1 hx6.2
  have t6 := tproj_lb (444369/500000) (91639/200000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (14599901/40000000) (46920059/125000000) _ _ _ _ (5924374184149/1000000000000) (1490678564029/250000000000) (4743888029307/1000000000000) (95678928149/20000000000) (2720280953677/500000000000) (-15005338221/10000000000) (359525124887/250000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (444369/500000) (91639/200000) (1363900702421/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (35/64) (9/16) (139/10) (46920059/125000000) (1363900702421/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b8 (s : ℂ) (h1 : (9/16) ≤ s.re) (h2 : s.re ≤ (37/64)) (h3 : (69/5) ≤ s.im) (h4 : s.im ≤ (277/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (9/16) (37/64) (69/5) (277/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 36 37 (669833761/1000000000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (69/5) (277/20) (39251/4096) (3466516747/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39251/4096) _ _ _ _ (3466516747/200000000000) cs34_0.1 cs34_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (34833/40000) (122847/250000) 2 (s.re - 1) s.im s.re s.im (669833761/1000000000) (27085111/40000000) _ _ _ _ (512013477/80000000) (2060270241/320000000) (195595029/16000000) (24551817/2000000) (-6469755949237/1000000000000) (-2144140702979/1000000000000) (-1166541734839/200000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 36 37 (529863829/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (69/5) (277/20) (62211/4096) (1101911231/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62211/4096) _ _ _ _ (1101911231/40000000000) cs34_1.1 cs34_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (34833/40000) (122847/250000) 3 (s.re - 1) s.im s.re s.im (529863829/1000000000) (134759473/250000000) _ _ _ _ (512013477/80000000) (2060270241/320000000) (195595029/16000000) (24551817/2000000) (-288277295157/50000000000) (5734569048739/1000000000000) (-8348849149/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 36 37 (448677267/1000000000) (458502023/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (69/5) (277/20) (39251/2048) (3466516747/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39251/2048) _ _ _ _ (3466516747/100000000000) cs34_2.1 cs34_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (34833/40000) (122847/250000) 4 (s.re - 1) s.im s.re s.im (448677267/1000000000) (458502023/1000000000) _ _ _ _ (512013477/80000000) (2060270241/320000000) (195595029/16000000) (24551817/2000000) (732682851727/125000000000) (421865304627/125000000000) (2072078045651/500000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 36 37 (197186859/500000000) (404416973/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (69/5) (277/20) (45569/2048) (4024509841/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (45569/2048) _ _ _ _ (4024509841/100000000000) cs34_3.1 cs34_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (34833/40000) (122847/250000) 5 (s.re - 1) s.im s.re s.im (197186859/500000000) (404416973/1000000000) _ _ _ _ (512013477/80000000) (2060270241/320000000) (195595029/16000000) (24551817/2000000) (-6482156167391/1000000000000) (-1821064495423/500000000000) (-1023608189371/250000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 36 37 (354920681/1000000000) (45624691/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (69/5) (277/20) (50731/2048) (2243628149/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (50731/2048) _ _ _ _ (2243628149/50000000000) cs34_4.1 cs34_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (34833/40000) (122847/250000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (354920681/1000000000) (45624691/125000000) _ _ _ _ (3056888720817/500000000000) (3076304807641/500000000000) (4486265984731/1000000000000) (4526636276003/1000000000000) (5443755471677/1000000000000) (-902566417251/500000000000) (40356950759/31250000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (34833/40000) (122847/250000) (1891907848113/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (9/16) (37/64) (277/20) (45624691/125000000) (1891907848113/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b9 (s : ℂ) (h1 : (9/16) ≤ s.re) (h2 : s.re ≤ (37/64)) (h3 : (277/20) ≤ s.im) (h4 : s.im ≤ (139/10)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (9/16) (37/64) (277/20) (139/10) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 36 37 (669833761/1000000000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (277/20) (139/10) (39393/4096) (1734319347/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39393/4096) _ _ _ _ (1734319347/100000000000) cs34_5.1 cs34_5.2 hx2.1 hx2.2
  have t2 := tproj_lb (863067/1000000) (50489/100000) 2 (s.re - 1) s.im s.re s.im (669833761/1000000000) (27085111/40000000) _ _ _ _ (21168431/3200000) (85169467/12800000) (1946636547/160000000) (488700827/40000000) (-332308243189/50000000000) (-2551116510857/1000000000000) (-6227734673257/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 36 37 (529863829/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (277/20) (139/10) (15609/1024) (137733773/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (15609/1024) _ _ _ _ (137733773/5000000000) cs34_6.1 cs34_6.2 hx3.1 hx3.2
  have t3 := tproj_lb (863067/1000000) (50489/100000) 3 (s.re - 1) s.im s.re s.im (529863829/1000000000) (134759473/250000000) _ _ _ _ (21168431/3200000) (85169467/12800000) (1946636547/160000000) (488700827/40000000) (-6131263286147/1000000000000) (5118376394663/1000000000000) (-27299220741/50000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 36 37 (448677267/1000000000) (458502023/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (277/20) (139/10) (39393/2048) (1734319347/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39393/2048) _ _ _ _ (1734319347/50000000000) cs34_7.1 cs34_7.2 hx4.1 hx4.2
  have t4 := tproj_lb (863067/1000000) (50489/100000) 4 (s.re - 1) s.im s.re s.im (448677267/1000000000) (458502023/1000000000) _ _ _ _ (21168431/3200000) (85169467/12800000) (1946636547/160000000) (488700827/40000000) (2950337077271/500000000000) (4150682742569/1000000000000) (4509815342237/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 36 37 (197186859/500000000) (404416973/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (277/20) (139/10) (22867/1024) (4033960907/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (22867/1024) _ _ _ _ (4033960907/100000000000) cs34_8.1 cs34_8.2 hx5.1 hx5.2
  have t5 := tproj_lb (863067/1000000) (50489/100000) 5 (s.re - 1) s.im s.re s.im (197186859/500000000) (404416973/1000000000) _ _ _ _ (21168431/3200000) (85169467/12800000) (1946636547/160000000) (488700827/40000000) (-102212282731/15625000000) (-456617489437/100000000000) (-2246083538021/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 36 37 (354920681/1000000000) (45624691/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (277/20) (139/10) (101829/4096) (8972185419/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (101829/4096) _ _ _ _ (8972185419/200000000000) cs34_9.1 cs34_9.2 hx6.1 hx6.2
  have t6 := tproj_lb (863067/1000000) (50489/100000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (354920681/1000000000) (45624691/125000000) _ _ _ _ (6179143237471/1000000000000) (6218256379051/1000000000000) (2210745352359/500000000000) (223101934107/50000000000) (1418631330201/250000000000) (-55982566591/40000000000) (758636062373/500000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (863067/1000000) (50489/100000) (344083997591/250000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (9/16) (37/64) (139/10) (45624691/125000000) (344083997591/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b10 (s : ℂ) (h1 : (37/64) ≤ s.re) (h2 : s.re ≤ (19/32)) (h3 : (69/5) ≤ s.im) (h4 : s.im ≤ (277/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (37/64) (19/32) (69/5) (277/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 37 38 (8282729/12500000) (167458441/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (69/5) (277/20) (39251/4096) (3466516747/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39251/4096) _ _ _ _ (3466516747/200000000000) cs34_0.1 cs34_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (848309/1000000) (529311/1000000) 2 (s.re - 1) s.im s.re s.im (8282729/12500000) (167458441/250000000) _ _ _ _ (2222915661/320000000) (1117813091/160000000) (1907471487/160000000) (3831162473/320000000) (-3510208394857/500000000000) (-2091126136939/1000000000000) (-762902386801/125000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 37 38 (104169181/200000000) (66232979/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (69/5) (277/20) (62211/4096) (1101911231/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62211/4096) _ _ _ _ (1101911231/40000000000) cs34_1.1 cs34_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (848309/1000000) (529311/1000000) 3 (s.re - 1) s.im s.re s.im (104169181/200000000) (66232979/125000000) _ _ _ _ (2222915661/320000000) (1117813091/160000000) (1907471487/160000000) (3831162473/320000000) (-3128134629641/500000000000) (1118487213773/200000000000) (-87935299521/250000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 37 38 (439063039/1000000000) (44867727/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (69/5) (277/20) (39251/2048) (3466516747/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39251/2048) _ _ _ _ (3466516747/100000000000) cs34_2.1 cs34_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (848309/1000000) (529311/1000000) 4 (s.re - 1) s.im s.re s.im (439063039/1000000000) (44867727/100000000) _ _ _ _ (2222915661/320000000) (1117813091/160000000) (1907471487/160000000) (3831162473/320000000) (3180955695137/500000000000) (658254798433/200000000000) (1059589227511/250000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 37 38 (384579879/1000000000) (394373721/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (69/5) (277/20) (45569/2048) (4024509841/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (45569/2048) _ _ _ _ (4024509841/100000000000) cs34_3.1 cs34_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (848309/1000000) (529311/1000000) 5 (s.re - 1) s.im s.re s.im (384579879/1000000000) (394373721/1000000000) _ _ _ _ (2222915661/320000000) (1117813091/160000000) (1907471487/160000000) (3831162473/320000000) (-3516936214299/500000000000) (-3552076184309/1000000000000) (-4174819944787/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 37 38 (345122039/1000000000) (88730171/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (69/5) (277/20) (50731/2048) (2243628149/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (50731/2048) _ _ _ _ (2243628149/50000000000) cs34_4.1 cs34_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (848309/1000000) (529311/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (345122039/1000000000) (88730171/250000000) _ _ _ _ (1579017965177/250000000000) (50843933401/8000000000) (1053047087843/250000000000) (4252906042173/1000000000000) (43936562593/7812500000) (-211996830281/125000000000) (677803355087/500000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (848309/1000000) (529311/1000000) (477698705891/250000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (37/64) (19/32) (277/20) (88730171/250000000) (477698705891/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b11 (s : ℂ) (h1 : (37/64) ≤ s.re) (h2 : s.re ≤ (19/32)) (h3 : (277/20) ≤ s.im) (h4 : s.im ≤ (139/10)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (37/64) (19/32) (277/20) (139/10) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 37 38 (8282729/12500000) (167458441/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (277/20) (139/10) (39393/4096) (1734319347/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39393/4096) _ _ _ _ (1734319347/100000000000) cs34_5.1 cs34_5.2 hx2.1 hx2.2
  have t2 := tproj_lb (835729/1000000) (548959/1000000) 2 (s.re - 1) s.im s.re s.im (8282729/12500000) (167458441/250000000) _ _ _ _ (2320162873/320000000) (1166562431/160000000) (1887657799/160000000) (3791432057/320000000) (-72825781477/10000000000) (-2474004643031/1000000000000) (-6535288574493/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 37 38 (104169181/200000000) (66232979/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (277/20) (139/10) (15609/1024) (137733773/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (15609/1024) _ _ _ _ (137733773/5000000000) cs34_6.1 cs34_6.2 hx3.1 hx3.2
  have t3 := tproj_lb (835729/1000000) (548959/1000000) 3 (s.re - 1) s.im s.re s.im (104169181/200000000) (66232979/125000000) _ _ _ _ (2320162873/320000000) (1166562431/160000000) (1887657799/160000000) (3791432057/320000000) (-3359185706393/500000000000) (496330099961/100000000000) (-232487083639/250000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 37 38 (439063039/1000000000) (44867727/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (277/20) (139/10) (39393/2048) (1734319347/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39393/2048) _ _ _ _ (1734319347/50000000000) cs34_7.1 cs34_7.2 hx4.1 hx4.2
  have t4 := tproj_lb (835729/1000000) (548959/1000000) 4 (s.re - 1) s.im s.re s.im (439063039/1000000000) (44867727/100000000) _ _ _ _ (2320162873/320000000) (1166562431/160000000) (1887657799/160000000) (3791432057/320000000) (6467425525793/1000000000000) (2012463154013/500000000000) (4606803882413/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 37 38 (384579879/1000000000) (394373721/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (277/20) (139/10) (22867/1024) (4033960907/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (22867/1024) _ _ _ _ (4033960907/100000000000) cs34_8.1 cs34_8.2 hx5.1 hx5.2
  have t5 := tproj_lb (835729/1000000) (548959/1000000) 5 (s.re - 1) s.im s.re s.im (384579879/1000000000) (394373721/1000000000) _ _ _ _ (2320162873/320000000) (1166562431/160000000) (1887657799/160000000) (3791432057/320000000) (-7167985284987/1000000000000) (-221407721707/50000000000) (-4573212770269/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 37 38 (345122039/1000000000) (88730171/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (277/20) (139/10) (101829/4096) (8972185419/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (101829/4096) _ _ _ _ (8972185419/200000000000) cs34_9.1 cs34_9.2 hx6.1 hx6.2
  have t6 := tproj_lb (835729/1000000) (548959/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (345122039/1000000000) (88730171/250000000) _ _ _ _ (256425667413/40000000000) (6450402587371/1000000000000) (255917004563/62500000000) (516948254651/125000000000) (2943559257971/500000000000) (-1297168946829/1000000000000) (1584092754199/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (835729/1000000) (548959/1000000) (1402955935419/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (37/64) (19/32) (139/10) (88730171/250000000) (1402955935419/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b12 (s : ℂ) (h1 : (19/32) ≤ s.re) (h2 : s.re ≤ (39/64)) (h3 : (69/5) ≤ s.im) (h4 : s.im ≤ (277/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (19/32) (39/64) (69/5) (277/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 38 39 (163870151/250000000) (662618323/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (69/5) (277/20) (39251/4096) (3466516747/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39251/4096) _ _ _ _ (3466516747/200000000000) cs34_0.1 cs34_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (412369/500000) (70667/125000) 2 (s.re - 1) s.im s.re s.im (163870151/250000000) (662618323/1000000000) _ _ _ _ (597326959/80000000) (1201238451/160000000) (464088751/40000000) (233045781/20000000) (-754436914163/100000000000) (-508804444799/250000000000) (-6347609820511/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 38 39 (25599073/50000000) (130211477/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (69/5) (277/20) (62211/4096) (1101911231/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62211/4096) _ _ _ _ (1101911231/40000000000) cs34_1.1 cs34_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (412369/500000) (70667/125000) 3 (s.re - 1) s.im s.re s.im (25599073/50000000) (130211477/250000000) _ _ _ _ (597326959/80000000) (1201238451/160000000) (464088751/40000000) (233045781/20000000) (-6723191251353/1000000000000) (680321223131/125000000000) (-333503225211/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 38 39 (429654823/1000000000) (219531521/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (69/5) (277/20) (39251/2048) (3466516747/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39251/2048) _ _ _ _ (3466516747/100000000000) cs34_2.1 cs34_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (412369/500000) (70667/125000) 4 (s.re - 1) s.im s.re s.im (429654823/1000000000) (219531521/500000000) _ _ _ _ (597326959/80000000) (1201238451/160000000) (464088751/40000000) (233045781/20000000) (3419060156759/500000000000) (1601537162293/500000000000) (4314247704943/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 38 39 (375029259/1000000000) (192289941/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (69/5) (277/20) (45569/2048) (4024509841/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (45569/2048) _ _ _ _ (4024509841/100000000000) cs34_3.1 cs34_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (412369/500000) (70667/125000) 5 (s.re - 1) s.im s.re s.im (375029259/1000000000) (192289941/500000000) _ _ _ _ (597326959/80000000) (1201238451/160000000) (464088751/40000000) (233045781/20000000) (-944853626323/125000000000) (-3457107859571/1000000000000) (-1059126925411/250000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 38 39 (335593917/1000000000) (172561021/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (69/5) (277/20) (50731/2048) (2243628149/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (50731/2048) _ _ _ _ (2243628149/50000000000) cs34_4.1 cs34_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (412369/500000) (70667/125000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (335593917/1000000000) (172561021/500000000) _ _ _ _ (3251003566797/500000000000) (6541928276639/1000000000000) (3935915170309/1000000000000) (994223896861/250000000000) (5789438239827/1000000000000) (-158590714309/100000000000) (282135893197/200000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (412369/500000) (70667/125000) (1940390185851/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (19/32) (39/64) (277/20) (172561021/500000000) (1940390185851/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b13 (s : ℂ) (h1 : (19/32) ≤ s.re) (h2 : s.re ≤ (39/64)) (h3 : (277/20) ≤ s.im) (h4 : s.im ≤ (139/10)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (19/32) (39/64) (277/20) (139/10) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 38 39 (163870151/250000000) (662618323/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (277/20) (139/10) (39393/4096) (1734319347/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39393/4096) _ _ _ _ (1734319347/100000000000) cs34_5.1 cs34_5.2 hx2.1 hx2.2
  have t2 := tproj_lb (403569/500000) (36887/62500) 2 (s.re - 1) s.im s.re s.im (163870151/250000000) (662618323/1000000000) _ _ _ _ (627700751/80000000) (1262140883/160000000) (228188101/20000000) (114589837/10000000) (-787925221111/100000000000) (-239272789401/100000000000) (-850800278893/125000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 38 39 (25599073/50000000) (130211477/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (277/20) (139/10) (15609/1024) (137733773/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (15609/1024) _ _ _ _ (137733773/5000000000) cs34_6.1 cs34_6.2 hx3.1 hx3.2
  have t3 := tproj_lb (403569/500000) (36887/62500) 3 (s.re - 1) s.im s.re s.im (25599073/50000000) (130211477/250000000) _ _ _ _ (627700751/80000000) (1262140883/160000000) (228188101/20000000) (114589837/10000000) (-7268819054963/1000000000000) (2399939714481/500000000000) (-642968550651/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 38 39 (429654823/1000000000) (219531521/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (277/20) (139/10) (39393/2048) (1734319347/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39393/2048) _ _ _ _ (1734319347/50000000000) cs34_7.1 cs34_7.2 hx4.1 hx4.2
  have t4 := tproj_lb (403569/500000) (36887/62500) 4 (s.re - 1) s.im s.re s.im (429654823/1000000000) (219531521/500000000) _ _ _ _ (627700751/80000000) (1262140883/160000000) (228188101/20000000) (114589837/10000000) (6998832550627/1000000000000) (1946200823857/500000000000) (4679471301739/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 38 39 (375029259/1000000000) (192289941/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (277/20) (139/10) (22867/1024) (4033960907/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (22867/1024) _ _ _ _ (4033960907/100000000000) cs34_8.1 cs34_8.2 hx5.1 hx5.2
  have t5 := tproj_lb (403569/500000) (36887/62500) 5 (s.re - 1) s.im s.re s.im (375029259/1000000000) (192289941/500000000) _ _ _ _ (627700751/80000000) (1262140883/160000000) (228188101/20000000) (114589837/10000000) (-310210822379/40000000000) (-1070669841243/250000000000) (-2314776680733/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 38 39 (335593917/1000000000) (172561021/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (277/20) (139/10) (101829/4096) (8972185419/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (101829/4096) _ _ _ _ (8972185419/200000000000) cs34_9.1 cs34_9.2 hx6.1 hx6.2
  have t6 := tproj_lb (403569/500000) (36887/62500) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (335593917/1000000000) (172561021/500000000) _ _ _ _ (3309304064627/500000000000) (6658895964217/1000000000000) (3767003705713/1000000000000) (11900522147/3125000000) (6078101441341/1000000000000) (-1194470637341/1000000000000) (204864598837/125000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (403569/500000) (36887/62500) (1442754786023/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (19/32) (39/64) (139/10) (172561021/500000000) (1442754786023/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b14 (s : ℂ) (h1 : (39/64) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (69/5) ≤ s.im) (h4 : s.im ≤ (277/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (39/64) (5/8) (69/5) (277/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 39 40 (10131559/15625000) (655480607/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (69/5) (277/20) (39251/4096) (3466516747/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39251/4096) _ _ _ _ (3466516747/200000000000) cs34_0.1 cs34_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (20009/25000) (74919/125000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (655480607/1000000000) _ _ _ _ (318336679/40000000) (40004451/5000000) (450789/40000) (90552863/8000000) (-1004990625803/125000000000) (-1977023526707/1000000000000) (-1313183100957/200000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 39 40 (503267881/1000000000) (511981463/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (69/5) (277/20) (62211/4096) (1101911231/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62211/4096) _ _ _ _ (1101911231/40000000000) cs34_1.1 cs34_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (20009/25000) (74919/125000) 3 (s.re - 1) s.im s.re s.im (503267881/1000000000) (511981463/1000000000) _ _ _ _ (318336679/40000000) (40004451/5000000) (450789/40000) (90552863/8000000) (-3582403806731/500000000000) (5286597844799/1000000000000) (-961608585181/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 39 40 (210224103/500000000) (214827413/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (69/5) (277/20) (39251/2048) (3466516747/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39251/2048) _ _ _ _ (3466516747/100000000000) cs34_2.1 cs34_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (20009/25000) (74919/125000) 4 (s.re - 1) s.im s.re s.im (210224103/500000000) (214827413/500000000) _ _ _ _ (318336679/40000000) (40004451/5000000) (450789/40000) (90552863/8000000) (11661684327/1600000000) (1555640670663/500000000000) (1093147891803/250000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 39 40 (182857909/500000000) (187514631/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (69/5) (277/20) (45569/2048) (4024509841/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (45569/2048) _ _ _ _ (4024509841/100000000000) cs34_3.1 cs34_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (20009/25000) (74919/125000) 5 (s.re - 1) s.im s.re s.im (182857909/500000000) (187514631/500000000) _ _ _ _ (318336679/40000000) (40004451/5000000) (450789/40000) (90552863/8000000) (-8055334679493/1000000000000) (-209891038523/62500000000) (-4280430720457/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 39 40 (326328847/1000000000) (1048731/3125000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (69/5) (277/20) (50731/2048) (2243628149/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (50731/2048) _ _ _ _ (2243628149/50000000000) cs34_4.1 cs34_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (20009/25000) (74919/125000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (326328847/1000000000) (1048731/3125000) _ _ _ _ (3335765649091/500000000000) (2147798581/320000000) (3659544316041/1000000000000) (37007074033/10000000000) (2970191943987/500000000000) (-368942192241/250000000000) (291386540817/200000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (20009/25000) (74919/125000) (989993217937/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (39/64) (5/8) (277/20) (1048731/3125000) (989993217937/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b15 (s : ℂ) (h1 : (39/64) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (277/20) ≤ s.im) (h4 : s.im ≤ (139/10)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (39/64) (5/8) (277/20) (139/10) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 39 40 (10131559/15625000) (655480607/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (277/20) (139/10) (39393/4096) (1734319347/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39393/4096) _ _ _ _ (1734319347/100000000000) cs34_5.1 cs34_5.2 hx2.1 hx2.2
  have t2 := tproj_lb (97213/125000) (628471/1000000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (655480607/1000000000) _ _ _ _ (336021309/40000000) (84441079/10000000) (440275081/40000000) (3537786267/320000000) (-8434336513531/1000000000000) (-288561799309/125000000000) (-7041717324477/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 39 40 (503267881/1000000000) (511981463/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (277/20) (139/10) (15609/1024) (137733773/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (15609/1024) _ _ _ _ (137733773/5000000000) cs34_6.1 cs34_6.2 hx3.1 hx3.2
  have t3 := tproj_lb (97213/125000) (628471/1000000) 3 (s.re - 1) s.im s.re s.im (503267881/1000000000) (511981463/1000000000) _ _ _ _ (336021309/40000000) (84441079/10000000) (440275081/40000000) (3537786267/320000000) (-7780899040023/1000000000000) (1157634477387/250000000000) (-1612926500559/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 39 40 (210224103/500000000) (214827413/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (277/20) (139/10) (39393/2048) (1734319347/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39393/2048) _ _ _ _ (1734319347/50000000000) cs34_7.1 cs34_7.2 hx4.1 hx4.2
  have t4 := tproj_lb (97213/125000) (628471/1000000) 4 (s.re - 1) s.im s.re s.im (210224103/500000000) (214827413/500000000) _ _ _ _ (336021309/40000000) (84441079/10000000) (440275081/40000000) (3537786267/320000000) (1498648438057/200000000000) (3755076279661/1000000000000) (945867064241/200000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 39 40 (182857909/500000000) (187514631/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (277/20) (139/10) (22867/1024) (4033960907/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (22867/1024) _ _ _ _ (4033960907/100000000000) cs34_8.1 cs34_8.2 hx5.1 hx5.2
  have t5 := tproj_lb (97213/125000) (628471/1000000) 5 (s.re - 1) s.im s.re s.im (182857909/500000000) (187514631/500000000) _ _ _ _ (336021309/40000000) (84441079/10000000) (440275081/40000000) (3537786267/320000000) (-4150810248203/500000000000) (-4131912087501/1000000000000) (-1165734637249/250000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 39 40 (326328847/1000000000) (1048731/3125000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (277/20) (139/10) (101829/4096) (8972185419/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (101829/4096) _ _ _ _ (8972185419/200000000000) cs34_9.1 cs34_9.2 hx6.1 hx6.2
  have t6 := tproj_lb (97213/125000) (628471/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (326328847/1000000000) (1048731/3125000) _ _ _ _ (340170878181/50000000000) (1711029684757/250000000000) (860439157207/250000000000) (3483062302329/1000000000000) (6247818467559/1000000000000) (-4267571053/3906250000) (210291215279/125000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (97213/125000) (628471/1000000) (298923078881/200000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (39/64) (5/8) (139/10) (1048731/3125000) (298923078881/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b16 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (41/64)) (h3 : (69/5) ≤ s.im) (h4 : s.im ≤ (139/10)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (5/8) (41/64) (69/5) (139/10) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 41 (641435007/1000000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (69/5) (139/10) (19661/2048) (3466656811/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (19661/2048) _ _ _ _ (3466656811/100000000000) cs34_10.1 cs34_10.2 hx2.1 hx2.2
  have t2 := tproj_lb (76323/100000) (64597/100000) 2 (s.re - 1) s.im s.re s.im (641435007/1000000000) (648419779/1000000000) _ _ _ _ (34512699/4000000) (278550311/32000000) (344471023/32000000) (43404543/4000000) (-8873023647377/1000000000000) (-283608151647/125000000000) (-7224621112603/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 41 (247351301/500000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (69/5) (139/10) (15581/1024) (1374268349/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (15581/1024) _ _ _ _ (1374268349/25000000000) cs34_11.1 cs34_11.2 hx3.1 hx3.2
  have t3 := tproj_lb (76323/100000) (64597/100000) 3 (s.re - 1) s.im s.re s.im (247351301/500000000) (125816971/250000000) _ _ _ _ (34512699/4000000) (278550311/32000000) (344471023/32000000) (43404543/4000000) (-1630030605339/200000000000) (2247368407489/500000000000) (-1839653582011/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 40 41 (102859717/250000000) (420448209/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (69/5) (139/10) (19661/1024) (3466656811/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (19661/1024) _ _ _ _ (3466656811/50000000000) cs34_12.1 cs34_12.2 hx4.1 hx4.2
  have t4 := tproj_lb (76323/100000) (64597/100000) 4 (s.re - 1) s.im s.re s.im (102859717/250000000) (420448209/1000000000) _ _ _ _ (34512699/4000000) (278550311/32000000) (344471023/32000000) (43404543/4000000) (7504956750973/1000000000000) (2951306847919/1000000000000) (4302113258637/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 40 41 (356633667/1000000000) (365715821/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (69/5) (139/10) (91303/4096) (16105660307/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91303/4096) _ _ _ _ (16105660307/200000000000) cs34_13.1 cs34_13.2 hx5.1 hx5.2
  have t5 := tproj_lb (76323/100000) (64597/100000) 5 (s.re - 1) s.im s.re s.im (356633667/1000000000) (365715821/1000000000) _ _ _ _ (34512699/4000000) (278550311/32000000) (344471023/32000000) (43404543/4000000) (-9017860508669/1000000000000) (-4076663029549/1000000000000) (-299304651649/62500000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 40 41 (317319567/1000000000) (6526577/20000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (69/5) (139/10) (50823/2048) (8963730207/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (50823/2048) _ _ _ _ (8963730207/100000000000) cs34_14.1 cs34_14.2 hx6.1 hx6.2
  have t6 := tproj_lb (76323/100000) (64597/100000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (317319567/1000000000) (6526577/20000000) _ _ _ _ (6873829127343/1000000000000) (6945618934933/1000000000000) (203360459519/62500000000) (3326734197223/1000000000000) (5915565580067/1000000000000) (-1334643648389/1000000000000) (72680808191/50000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (76323/100000) (64597/100000) (530755051459/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (5/8) (41/64) (139/10) (6526577/20000000) (530755051459/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b17 (s : ℂ) (h1 : (41/64) ≤ s.re) (h2 : s.re ≤ (21/32)) (h3 : (69/5) ≤ s.im) (h4 : s.im ≤ (139/10)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (41/64) (21/32) (69/5) (139/10) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 41 42 (634525477/1000000000) (64143501/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (69/5) (139/10) (19661/2048) (3466656811/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (19661/2048) _ _ _ _ (3466656811/100000000000) cs34_10.1 cs34_10.2 hx2.1 hx2.2
  have t2 := tproj_lb (735751/1000000) (42319/62500) 2 (s.re - 1) s.im s.re s.im (634525477/1000000000) (64143501/100000000) _ _ _ _ (2905479899/320000000) (1465412991/160000000) (103861183/10000000) (209405463/20000000) (-9335939404007/1000000000000) (-273653826081/125000000000) (-92408094279/12500000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 41 42 (243141549/500000000) (98940521/200000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (69/5) (139/10) (15581/1024) (1374268349/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (15581/1024) _ _ _ _ (1374268349/25000000000) cs34_11.1 cs34_11.2 hx3.1 hx3.2
  have t3 := tproj_lb (735751/1000000) (42319/62500) 3 (s.re - 1) s.im s.re s.im (243141549/500000000) (98940521/200000000) _ _ _ _ (2905479899/320000000) (1465412991/160000000) (103861183/10000000) (209405463/20000000) (-8575355799159/1000000000000) (542081802773/125000000000) (-2096896613007/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 41 42 (402622581/1000000000) (411438871/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (69/5) (139/10) (19661/1024) (3466656811/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (19661/1024) _ _ _ _ (3466656811/50000000000) cs34_12.1 cs34_12.2 hx4.1 hx4.2
  have t4 := tproj_lb (735751/1000000) (42319/62500) 4 (s.re - 1) s.im s.re s.im (402622581/1000000000) (411438871/1000000000) _ _ _ _ (2905479899/320000000) (1465412991/160000000) (103861183/10000000) (209405463/20000000) (3948818408627/500000000000) (2847507745193/1000000000000) (86524756739/20000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 41 42 (347777061/1000000000) (35663367/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (69/5) (139/10) (91303/4096) (16105660307/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91303/4096) _ _ _ _ (16105660307/200000000000) cs34_13.1 cs34_13.2 hx5.1 hx5.2
  have t5 := tproj_lb (735751/1000000) (42319/62500) 5 (s.re - 1) s.im s.re s.im (347777061/1000000000) (35663367/100000000) _ _ _ _ (2905479899/320000000) (1465412991/160000000) (103861183/10000000) (209405463/20000000) (-9488332569429/1000000000000) (-491697095623/125000000000) (-4786704784339/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 41 42 (61711803/200000000) (31731957/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (69/5) (139/10) (50823/2048) (8963730207/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (50823/2048) _ _ _ _ (8963730207/100000000000) cs34_14.1 cs34_14.2 hx6.1 hx6.2
  have t6 := tproj_lb (735751/1000000) (42319/62500) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (61711803/200000000) (31731957/100000000) _ _ _ _ (701409849779/100000000000) (7086404582721/1000000000000) (296315826763/100000000000) (1518027594793/500000000000) (6036280343903/1000000000000) (-304506727523/250000000000) (1486715533557/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (735751/1000000) (42319/62500) (38520569701/62500000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (41/64) (21/32) (139/10) (31731957/100000000) (38520569701/62500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b18 (s : ℂ) (h1 : (21/32) ≤ s.re) (h2 : s.re ≤ (11/16)) (h3 : (69/5) ≤ s.im) (h4 : s.im ≤ (139/10)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (21/32) (11/16) (69/5) (139/10) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 42 44 (124185781/200000000) (15863137/25000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (69/5) (139/10) (19661/2048) (3466656811/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (19661/2048) _ _ _ _ (3466656811/100000000000) cs34_10.1 cs34_10.2 hx2.1 hx2.2
  have t2 := tproj_lb (694607/1000000) (719249/1000000) 2 (s.re - 1) s.im s.re s.im (124185781/200000000) (15863137/25000000) _ _ _ _ (1549898407/160000000) (782439713/80000000) (784827353/80000000) (1584364663/160000000) (-9969626027229/1000000000000) (-414093735403/200000000000) (-238742089733/31250000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 42 44 (93974307/200000000) (486283101/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (69/5) (139/10) (15581/1024) (1374268349/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (15581/1024) _ _ _ _ (1374268349/25000000000) cs34_11.1 cs34_11.2 hx3.1 hx3.2
  have t3 := tproj_lb (694607/1000000) (719249/1000000) 3 (s.re - 1) s.im s.re s.im (93974307/200000000) (486283101/1000000000) _ _ _ _ (1549898407/160000000) (782439713/80000000) (784827353/80000000) (1584364663/160000000) (-2289354254253/250000000000) (4096242831933/1000000000000) (-1230581738711/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 42 44 (77110541/200000000) (50327823/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (69/5) (139/10) (19661/1024) (3466656811/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (19661/1024) _ _ _ _ (3466656811/50000000000) cs34_12.1 cs34_12.2 hx4.1 hx4.2
  have t4 := tproj_lb (694607/1000000) (719249/1000000) 4 (s.re - 1) s.im s.re s.im (77110541/200000000) (50327823/125000000) _ _ _ _ (1549898407/160000000) (782439713/80000000) (784827353/80000000) (1584364663/160000000) (131653538611/15625000000) (672412535943/250000000000) (4285602076229/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 42 44 (330718219/1000000000) (43472133/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (69/5) (139/10) (91303/4096) (16105660307/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91303/4096) _ _ _ _ (16105660307/200000000000) cs34_13.1 cs34_13.2 hx5.1 hx5.2
  have t5 := tproj_lb (694607/1000000) (719249/1000000) 5 (s.re - 1) s.im s.re s.im (330718219/1000000000) (43472133/125000000) _ _ _ _ (1549898407/160000000) (782439713/80000000) (784827353/80000000) (1584364663/160000000) (-10132363037681/1000000000000) (-372018710517/100000000000) (-2408799608797/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 42 44 (145878409/500000000) (154279509/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (69/5) (139/10) (50823/2048) (8963730207/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (50823/2048) _ _ _ _ (8963730207/100000000000) cs34_14.1 cs34_14.2 hx6.1 hx6.2
  have t6 := tproj_lb (694607/1000000) (719249/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (145878409/500000000) (154279509/500000000) _ _ _ _ (7188019650641/1000000000000) (7270652655693/1000000000000) (1267920411457/500000000000) (2618270443229/1000000000000) (1546488894561/250000000000) (-1050416958391/1000000000000) (374582101611/250000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (694607/1000000) (719249/1000000) (552285959951/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (21/32) (11/16) (139/10) (154279509/500000000) (552285959951/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b19 (s : ℂ) (h1 : (11/16) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (69/5) ≤ s.im) (h4 : s.im ≤ (139/10)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (11/16) (3/4) (69/5) (139/10) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 44 48 (148650889/250000000) (155232227/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (69/5) (139/10) (19661/2048) (3466656811/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (19661/2048) _ _ _ _ (3466656811/100000000000) cs34_10.1 cs34_10.2 hx2.1 hx2.2
  have t2 := tproj_lb (615049/1000000) (788361/1000000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (155232227/250000000) _ _ _ _ (854974319/80000000) (216089113/20000000) (173695329/20000000) (703643513/80000000) (-11013385999571/1000000000000) (-1839061281123/1000000000000) (-7980456055129/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 44 48 (54836417/125000000) (234935769/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (69/5) (139/10) (15581/1024) (1374268349/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (15581/1024) _ _ _ _ (1374268349/25000000000) cs34_11.1 cs34_11.2 hx3.1 hx3.2
  have t3 := tproj_lb (615049/1000000) (788361/1000000) 3 (s.re - 1) s.im s.re s.im (54836417/125000000) (234935769/500000000) _ _ _ _ (854974319/80000000) (216089113/20000000) (173695329/20000000) (703643513/80000000) (-2023228716743/200000000000) (3626266304999/1000000000000) (-1524704309191/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 44 48 (353553389/1000000000) (96388177/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (69/5) (139/10) (19661/1024) (3466656811/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (19661/1024) _ _ _ _ (3466656811/50000000000) cs34_12.1 cs34_12.2 hx4.1 hx4.2
  have t4 := tproj_lb (615049/1000000) (788361/1000000) 4 (s.re - 1) s.im s.re s.im (353553389/1000000000) (96388177/250000000) _ _ _ _ (854974319/80000000) (216089113/20000000) (173695329/20000000) (703643513/80000000) (929591928943/100000000000) (37204015701/15625000000) (103210863553/25000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 44 48 (59813951/200000000) (165359111/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (69/5) (139/10) (91303/4096) (16105660307/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91303/4096) _ _ _ _ (16105660307/200000000000) cs34_13.1 cs34_13.2 hx5.1 hx5.2
  have t5 := tproj_lb (615049/1000000) (788361/1000000) 5 (s.re - 1) s.im s.re s.im (59813951/200000000) (165359111/500000000) _ _ _ _ (854974319/80000000) (216089113/20000000) (173695329/20000000) (703643513/80000000) (-5596580298849/500000000000) (-3304397762499/1000000000000) (-2397303362113/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 44 48 (260847429/1000000000) (291756821/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (69/5) (139/10) (50823/2048) (8963730207/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (50823/2048) _ _ _ _ (8963730207/100000000000) cs34_14.1 cs34_14.2 hx6.1 hx6.2
  have t6 := tproj_lb (615049/1000000) (788361/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (260847429/1000000000) (291756821/1000000000) _ _ _ _ (1859561190977/250000000000) (7540214265313/1000000000000) (217961467539/125000000000) (1844872536717/1000000000000) (200040544571/31250000000) (-185034877093/250000000000) (1476698488047/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (615049/1000000) (788361/1000000) (46784061993/100000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (11/16) (3/4) (139/10) (291756821/1000000000) (46784061993/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b20 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (7/8)) (h3 : (69/5) ≤ s.im) (h4 : s.im ≤ (139/10)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (3/4) (7/8) (69/5) (139/10) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (69/5) (139/10) (19661/2048) (3466656811/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (19661/2048) _ _ _ _ (3466656811/100000000000) cs34_10.1 cs34_10.2 hx2.1 hx2.2
  have t2 := tproj_lb (238617/500000) (878661/1000000) 2 (s.re - 1) s.im s.re s.im (109050773/200000000) (594603559/1000000000) _ _ _ _ (120062133/10000000) (243074673/20000000) (267826473/40000000) (137064357/20000000) (-12388755561547/1000000000000) (-14329401029/10000000000) (-1027303679187/125000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (69/5) (139/10) (15581/1024) (1374268349/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (15581/1024) _ _ _ _ (1374268349/25000000000) cs34_11.1 cs34_11.2 hx3.1 hx3.2
  have t3 := tproj_lb (238617/500000) (878661/1000000) 3 (s.re - 1) s.im s.re s.im (76480179/200000000) (438691339/1000000000) _ _ _ _ (120062133/10000000) (243074673/20000000) (267826473/40000000) (137064357/20000000) (-11379464053021/1000000000000) (559145787177/200000000000) (-1882805126079/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 48 56 (297301777/1000000000) (22097087/62500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (69/5) (139/10) (19661/1024) (3466656811/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (19661/1024) _ _ _ _ (3466656811/50000000000) cs34_12.1 cs34_12.2 hx4.1 hx4.2
  have t4 := tproj_lb (238617/500000) (878661/1000000) 4 (s.re - 1) s.im s.re s.im (297301777/1000000000) (22097087/62500000) _ _ _ _ (120062133/10000000) (243074673/20000000) (267826473/40000000) (137064357/20000000) (652702586079/62500000000) (458928647719/250000000000) (456319428629/125000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 48 56 (244568907/1000000000) (149534879/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (69/5) (139/10) (91303/4096) (16105660307/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91303/4096) _ _ _ _ (16105660307/200000000000) cs34_13.1 cs34_13.2 hx5.1 hx5.2
  have t5 := tproj_lb (238617/500000) (878661/1000000) 5 (s.re - 1) s.im s.re s.im (244568907/1000000000) (149534879/500000000) _ _ _ _ (120062133/10000000) (243074673/20000000) (267826473/40000000) (137064357/20000000) (-6295490351987/500000000000) (-2574685312783/1000000000000) (-4535592065541/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 48 56 (104252783/500000000) (32605929/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (69/5) (139/10) (50823/2048) (8963730207/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (50823/2048) _ _ _ _ (8963730207/100000000000) cs34_14.1 cs34_14.2 hx6.1 hx6.2
  have t6 := tproj_lb (238617/500000) (878661/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (104252783/500000000) (32605929/125000000) _ _ _ _ (12270125893/1600000000) (3902242360391/500000000000) (3492132453/7812500000) (145973249297/250000000000) (3299868105309/500000000000) (-937001917/4000000000) (1327239205283/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (238617/500000) (878661/1000000) (5804702289/12500000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (3/4) (7/8) (139/10) (32605929/125000000) (5804702289/12500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_34_b21 (s : ℂ) (h1 : (7/8) ≤ s.re) (h2 : s.re ≤ (1)) (h3 : (69/5) ≤ s.im) (h4 : s.im ≤ (139/10)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (7/8) (1) (69/5) (139/10) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (69/5) (139/10) (19661/2048) (3466656811/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (19661/2048) _ _ _ _ (3466656811/100000000000) cs34_10.1 cs34_10.2 hx2.1 hx2.2
  have t2 := tproj_lb (343833/1000000) (234731/250000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (136313467/250000000) _ _ _ _ (516566883/40000000) (32627609/2500000) (23724477/5000000) (24483221/5000000) (-2660683435061/200000000000) (-1023839894979/1000000000000) (-7811992335403/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (69/5) (139/10) (15581/1024) (1374268349/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (15581/1024) _ _ _ _ (1374268349/25000000000) cs34_11.1 cs34_11.2 hx3.1 hx3.2
  have t3 := tproj_lb (343833/1000000) (234731/250000) 3 (s.re - 1) s.im s.re s.im (83333333/250000000) (191200449/500000000) _ _ _ _ (516566883/40000000) (32627609/2500000) (23724477/5000000) (24483221/5000000) (-152745121147/12500000000) (198119942647/100000000000) (-195758863977/50000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 56 64 (249999999/1000000000) (14865089/50000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (69/5) (139/10) (19661/1024) (3466656811/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (19661/1024) _ _ _ _ (3466656811/50000000000) cs34_12.1 cs34_12.2 hx4.1 hx4.2
  have t4 := tproj_lb (343833/1000000) (234731/250000) 4 (s.re - 1) s.im s.re s.im (249999999/1000000000) (14865089/50000000) _ _ _ _ (516566883/40000000) (32627609/2500000) (23724477/5000000) (24483221/5000000) (2808250461591/250000000000) (1300883160711/1000000000000) (1566735619617/500000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 56 64 (199999999/1000000000) (24456891/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (69/5) (139/10) (91303/4096) (16105660307/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91303/4096) _ _ _ _ (16105660307/200000000000) cs34_13.1 cs34_13.2 hx5.1 hx5.2
  have t5 := tproj_lb (343833/1000000) (234731/250000) 5 (s.re - 1) s.im s.re s.im (199999999/1000000000) (24456891/100000000) _ _ _ _ (516566883/40000000) (32627609/2500000) (23724477/5000000) (24483221/5000000) (-676028629829/50000000000) (-1839620187131/1000000000000) (-3756625606503/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 56 64 (33333333/200000000) (208505569/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (69/5) (139/10) (50823/2048) (8963730207/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (50823/2048) _ _ _ _ (8963730207/100000000000) cs34_14.1 cs34_14.2 hx6.1 hx6.2
  have t6 := tproj_lb (343833/1000000) (234731/250000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (33333333/200000000) (208505569/1000000000) _ _ _ _ (7731865742161/1000000000000) (1572069201889/200000000000) (-582573061/800000000) (-149460059887/250000000000) (1663496357223/250000000000) (132667122987/1000000000000) (226221749467/200000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (343833/1000000) (234731/250000) (1694956840123/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (7/8) (1) (139/10) (208505569/1000000000) (1694956840123/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

set_option maxHeartbeats 8000000 in
theorem rcband_34 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ 1) (h3 : (69/5) ≤ s.im) (h4 : s.im ≤ (139/10)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  rcases le_total s.re (3/4) with hh | hh
  · 
    rcases le_total s.re (5/8) with hh | hh
    · 
      rcases le_total s.re (9/16) with hh | hh
      · 
        rcases le_total s.re (17/32) with hh | hh
        · 
          rcases le_total s.re (33/64) with hh | hh
          · 
            rcases le_total s.im (277/20) with hh | hh
            · 
              exact rcband_34_b0 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcband_34_b1 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            rcases le_total s.im (277/20) with hh | hh
            · 
              exact rcband_34_b2 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcband_34_b3 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          rcases le_total s.re (35/64) with hh | hh
          · 
            rcases le_total s.im (277/20) with hh | hh
            · 
              exact rcband_34_b4 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcband_34_b5 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            rcases le_total s.im (277/20) with hh | hh
            · 
              exact rcband_34_b6 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcband_34_b7 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
      · 
        rcases le_total s.re (19/32) with hh | hh
        · 
          rcases le_total s.re (37/64) with hh | hh
          · 
            rcases le_total s.im (277/20) with hh | hh
            · 
              exact rcband_34_b8 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcband_34_b9 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            rcases le_total s.im (277/20) with hh | hh
            · 
              exact rcband_34_b10 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcband_34_b11 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          rcases le_total s.re (39/64) with hh | hh
          · 
            rcases le_total s.im (277/20) with hh | hh
            · 
              exact rcband_34_b12 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcband_34_b13 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            rcases le_total s.im (277/20) with hh | hh
            · 
              exact rcband_34_b14 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcband_34_b15 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
    · 
      rcases le_total s.re (11/16) with hh | hh
      · 
        rcases le_total s.re (21/32) with hh | hh
        · 
          rcases le_total s.re (41/64) with hh | hh
          · 
            exact rcband_34_b16 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            exact rcband_34_b17 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          exact rcband_34_b18 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
      · 
        exact rcband_34_b19 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
  · 
    rcases le_total s.re (7/8) with hh | hh
    · 
      exact rcband_34_b20 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
    · 
      exact rcband_34_b21 s (by linarith) (by linarith) (by linarith) (by linarith) hs1

end EM

#print axioms EM.rcband_34
