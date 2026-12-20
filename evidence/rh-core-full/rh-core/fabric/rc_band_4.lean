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
theorem cs4_0 : ((2443488801721/25000000000000) ≤ Real.cos (6033/4096) ∧ Real.cos (6033/4096) ≤ (97739684119/1000000000000)) ∧ ((49760598227969/50000000000000) ≤ Real.sin (6033/4096) ∧ Real.sin (6033/4096) ≤ (3980848165251/4000000000000)) := by
  have h0 := trig_base (6033/8388608) (99999974138311/100000000000000) (19999994827663/20000000000000) (8989869773/12500000000000) (17979739547/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (6033/8388608) (99999974138311/100000000000000) (19999994827663/20000000000000) (8989869773/12500000000000) (17979739547/25000000000000) (24999987069157/25000000000000) (99999948276637/100000000000000) (12499987069157/12500000000000) (49999948276637/50000000000000) (143837879169/100000000000000) (71918939589/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/8388608) = (6033/4194304) by norm_num] at h1
  have h2 := trig_dbl (6033/4194304) (12499987069157/12500000000000) (49999948276637/50000000000000) (143837879169/100000000000000) (71918939589/50000000000000) (99999793106619/100000000000000) (3124993534583/3125000000000) (49999793106619/50000000000000) (1562493534583/1562500000000) (143837730373/50000000000000) (57535092153/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/4194304) = (6033/2097152) by norm_num] at h2
  have h3 := trig_dbl (6033/2097152) (49999793106619/50000000000000) (1562493534583/1562500000000) (143837730373/50000000000000) (57535092153/20000000000000) (24999793107047/25000000000000) (99999172428337/100000000000000) (12499793107047/12500000000000) (49999172428337/50000000000000) (287674270383/50000000000000) (115069708161/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/2097152) = (6033/1048576) by norm_num] at h3
  have h4 := trig_dbl (6033/1048576) (12499793107047/12500000000000) (49999172428337/50000000000000) (287674270383/50000000000000) (115069708161/20000000000000) (99996689740147/100000000000000) (99996689740743/100000000000000) (49996689740147/50000000000000) (49996689740743/50000000000000) (575339017921/50000000000000) (46027121437/4000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/1048576) = (6033/524288) by norm_num] at h4
  have h5 := trig_dbl (6033/524288) (49996689740147/50000000000000) (49996689740743/50000000000000) (575339017921/50000000000000) (46027121437/4000000000000) (999867593989/1000000000000) (19997351880257/20000000000000) (499867593989/500000000000) (9997351880257/10000000000000) (2301203709951/100000000000000) (1150601855073/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/524288) = (6033/262144) by norm_num] at h5
  have h6 := trig_dbl (6033/262144) (499867593989/500000000000) (9997351880257/10000000000000) (2301203709951/100000000000000) (1150601855073/50000000000000) (4997352230407/5000000000000) (99947044617679/100000000000000) (2497352230407/2500000000000) (49947044617679/50000000000000) (4601188647087/100000000000000) (4601188647697/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/262144) = (6033/131072) by norm_num] at h6
  have h7 := trig_dbl (6033/131072) (2497352230407/2500000000000) (49947044617679/50000000000000) (4601188647087/100000000000000) (4601188647697/100000000000000) (99788290603501/100000000000000) (99788290641617/100000000000000) (49788290603501/50000000000000) (49788290641617/50000000000000) (459631549213/5000000000000) (2298157746809/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/131072) = (6033/65536) by norm_num] at h7
  have h8 := trig_dbl (6033/65536) (49788290603501/50000000000000) (49788290641617/50000000000000) (459631549213/5000000000000) (2298157746809/25000000000000) (49577477624373/50000000000000) (49577477700283/50000000000000) (24577477624373/25000000000000) (24577477700283/25000000000000) (18307415314203/100000000000000) (9153707667073/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/65536) = (6033/32768) by norm_num] at h8
  have h9 := trig_dbl (6033/32768) (24577477624373/25000000000000) (24577477700283/25000000000000) (18307415314203/100000000000000) (9153707667073/50000000000000) (12081048127531/12500000000000) (48324192808633/50000000000000) (5831048127531/6250000000000) (23324192808633/25000000000000) (17998003609797/50000000000000) (140609403789/390625000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/32768) = (6033/16384) by norm_num] at h9
  have h10 := trig_dbl (6033/16384) (5831048127531/6250000000000) (23324192808633/25000000000000) (17998003609797/50000000000000) (140609403789/390625000000) (87042872999891/100000000000000) (43521437613943/50000000000000) (37042872999891/50000000000000) (18521437613943/25000000000000) (67166224158849/100000000000000) (67166225299079/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/16384) = (6033/8192) by norm_num] at h10
  have h11 := trig_dbl (6033/8192) (37042872999891/50000000000000) (18521437613943/25000000000000) (67166224158849/100000000000000) (67166225299079/100000000000000) (27443488801721/50000000000000) (1097739684119/2000000000000) (2443488801721/25000000000000) (97739684119/1000000000000) (49760598227969/50000000000000) (3980848165251/4000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/8192) = (6033/4096) by norm_num] at h11
  exact h11

theorem cs4_1 : ((-6915816056473/10000000000000) ≤ Real.cos (4781/2048) ∧ Real.cos (4781/2048) ≤ (-6915814672191/10000000000000)) ∧ ((2889193186861/4000000000000) ≤ Real.sin (4781/2048) ∧ Real.sin (4781/2048) ≤ (72229848859359/100000000000000)) := by
  have h0 := trig_base (4781/8388608) (99999983758441/100000000000000) (99999983758443/100000000000000) (7124244781/12500000000000) (227975833/400000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (4781/8388608) (99999983758441/100000000000000) (99999983758443/100000000000000) (7124244781/12500000000000) (227975833/400000000000) (24999991879221/25000000000000) (99999967516889/100000000000000) (12499991879221/12500000000000) (49999967516889/50000000000000) (56993948991/50000000000000) (113987897987/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4781/8388608) = (4781/4194304) by norm_num] at h1
  have h2 := trig_dbl (4781/4194304) (12499991879221/12500000000000) (49999967516889/50000000000000) (56993948991/50000000000000) (113987897987/100000000000000) (49999935033789/50000000000000) (99999870067599/100000000000000) (24999935033789/25000000000000) (49999870067599/50000000000000) (14248477991/6250000000000) (227975647867/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4781/4194304) = (4781/2097152) by norm_num] at h2
  have h3 := trig_dbl (4781/2097152) (24999935033789/25000000000000) (49999870067599/50000000000000) (14248477991/6250000000000) (227975647867/100000000000000) (99999480270987/100000000000000) (3124983758471/3125000000000) (49999480270987/50000000000000) (1562483758471/1562500000000) (227975055427/50000000000000) (227975055439/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4781/2097152) = (4781/1048576) by norm_num] at h3
  have h4 := trig_dbl (4781/1048576) (49999480270987/50000000000000) (1562483758471/1562500000000) (227975055427/50000000000000) (227975055439/50000000000000) (3124935034211/3125000000000) (99997921095093/100000000000000) (1562435034211/1562500000000) (49997921095093/50000000000000) (911890742887/100000000000000) (455945371469/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4781/1048576) = (4781/524288) by norm_num] at h4
  have h5 := trig_dbl (4781/524288) (1562435034211/1562500000000) (49997921095093/50000000000000) (911890742887/100000000000000) (455945371469/50000000000000) (99991684551881/100000000000000) (49995842276623/50000000000000) (49991684551881/50000000000000) (24995842276623/25000000000000) (364741131279/20000000000000) (1823705656511/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4781/524288) = (4781/262144) by norm_num] at h5
  have h6 := trig_dbl (4781/262144) (49991684551881/50000000000000) (24995842276623/25000000000000) (364741131279/20000000000000) (1823705656511/100000000000000) (99966740973391/100000000000000) (99966740978851/100000000000000) (49966740973391/50000000000000) (49966740978851/50000000000000) (3646804715599/100000000000000) (3646804715931/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4781/262144) = (4781/131072) by norm_num] at h6
  have h7 := trig_dbl (4781/131072) (49966740973391/50000000000000) (49966740978851/50000000000000) (3646804715599/100000000000000) (3646804715931/100000000000000) (49933504070039/50000000000000) (6241688010119/6250000000000) (24933504070039/25000000000000) (3116688010119/3125000000000) (1457751572839/20000000000000) (911094733207/12500000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4781/131072) = (4781/65536) by norm_num] at h7
  have h8 := trig_dbl (4781/65536) (24933504070039/25000000000000) (3116688010119/3125000000000) (1457751572839/20000000000000) (911094733207/12500000000000) (12433592504213/12500000000000) (99468740120777/100000000000000) (6183592504213/6250000000000) (49468740120777/50000000000000) (7269370954897/50000000000000) (14538741919073/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4781/65536) = (4781/32768) by norm_num] at h8
  have h9 := trig_dbl (4781/32768) (6183592504213/6250000000000) (49468740120777/50000000000000) (7269370954897/50000000000000) (14538741919073/100000000000000) (97886249620887/100000000000000) (97886249965479/100000000000000) (47886249620887/50000000000000) (47886249965479/50000000000000) (7192132439527/25000000000000) (28768529827107/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4781/32768) = (4781/16384) by norm_num] at h9
  have h10 := trig_dbl (4781/16384) (47886249620887/50000000000000) (47886249965479/50000000000000) (7192132439527/25000000000000) (28768529827107/100000000000000) (22930929027539/25000000000000) (45861858715127/50000000000000) (10430929027539/12500000000000) (20861858715127/25000000000000) (55104679888907/100000000000000) (6888085052201/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4781/16384) = (4781/8192) by norm_num] at h10
  have h11 := trig_dbl (4781/8192) (10430929027539/12500000000000) (20861858715127/25000000000000) (55104679888907/100000000000000) (6888085052201/12500000000000) (13926947888327/20000000000000) (17408685961997/25000000000000) (3926947888327/10000000000000) (4908685961997/12500000000000) (91966880801031/100000000000000) (1839337691863/2000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4781/8192) = (4781/4096) by norm_num] at h11
  have h12 := trig_dbl (4781/4096) (3926947888327/10000000000000) (4908685961997/12500000000000) (91966880801031/100000000000000) (1839337691863/2000000000000) (3084183943527/20000000000000) (3084185327809/20000000000000) (-6915816056473/10000000000000) (-6915814672191/10000000000000) (2889193186861/4000000000000) (72229848859359/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4781/4096) = (4781/2048) by norm_num] at h12
  exact h12

theorem cs4_2 : ((-753724914773/10000000000000) ≤ Real.cos (6743/4096) ∧ Real.cos (6743/4096) ≤ (-471077013003/6250000000000)) ∧ ((49857768392431/50000000000000) ≤ Real.sin (6743/4096) ∧ Real.sin (6743/4096) ≤ (49857774181279/50000000000000)) := by
  have h0 := trig_base (6743/8388608) (19999993538601/20000000000000) (99999967693011/100000000000000) (16076563057/20000000000000) (8038281529/10000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (6743/8388608) (19999993538601/20000000000000) (99999967693011/100000000000000) (16076563057/20000000000000) (8038281529/10000000000000) (4999996769301/5000000000000) (99999935386033/100000000000000) (2499996769301/2500000000000) (49999935386033/50000000000000) (160765578631/100000000000000) (80382789321/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/8388608) = (6743/4194304) by norm_num] at h1
  have h2 := trig_dbl (6743/4194304) (2499996769301/2500000000000) (49999935386033/50000000000000) (160765578631/100000000000000) (80382789321/50000000000000) (49999870772123/50000000000000) (99999741544299/100000000000000) (24999870772123/25000000000000) (49999741544299/50000000000000) (321530741753/100000000000000) (20095671361/6250000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/4194304) = (6743/2097152) by norm_num] at h2
  have h3 := trig_dbl (6743/2097152) (24999870772123/25000000000000) (49999741544299/50000000000000) (321530741753/100000000000000) (20095671361/6250000000000) (19999793235931/20000000000000) (24999741544967/25000000000000) (9999793235931/10000000000000) (12499741544967/12500000000000) (643058159447/100000000000000) (321529079747/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/2097152) = (6743/1048576) by norm_num] at h3
  have h4 := trig_dbl (6743/1048576) (9999793235931/10000000000000) (12499741544967/12500000000000) (643058159447/100000000000000) (321529079747/50000000000000) (99995864761371/100000000000000) (6249741547639/6250000000000) (49995864761371/50000000000000) (3124741547639/3125000000000) (1286089726629/100000000000000) (128608972673/10000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/1048576) = (6743/524288) by norm_num] at h4
  have h5 := trig_dbl (6743/524288) (49995864761371/50000000000000) (3124741547639/3125000000000) (1286089726629/100000000000000) (128608972673/10000000000000) (99983459729491/100000000000000) (12497932466613/12500000000000) (49983459729491/50000000000000) (6247932466613/6250000000000) (2571966721741/100000000000000) (642991680497/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/524288) = (6743/262144) by norm_num] at h5
  have h6 := trig_dbl (6743/262144) (49983459729491/50000000000000) (6247932466613/6250000000000) (2571966721741/100000000000000) (642991680497/25000000000000) (19986769972237/20000000000000) (49966924937417/50000000000000) (9986769972237/10000000000000) (24966924937417/25000000000000) (5142231802469/100000000000000) (1028446360663/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/262144) = (6743/131072) by norm_num] at h6
  have h7 := trig_dbl (6743/131072) (9986769972237/10000000000000) (24966924937417/25000000000000) (5142231802469/100000000000000) (1028446360663/20000000000000) (49867787239187/50000000000000) (99735574532899/100000000000000) (24867787239187/25000000000000) (49735574532899/50000000000000) (2054171446207/20000000000000) (5135428617767/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/131072) = (6743/65536) by norm_num] at h7
  have h8 := trig_dbl (6743/65536) (24867787239187/25000000000000) (49735574532899/50000000000000) (2054171446207/20000000000000) (5135428617767/50000000000000) (19789018949551/20000000000000) (98945094964703/100000000000000) (9789018949551/10000000000000) (48945094964703/50000000000000) (4086615878167/20000000000000) (20433079422187/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/65536) = (6743/32768) by norm_num] at h8
  have h9 := trig_dbl (6743/32768) (9789018949551/10000000000000) (48945094964703/50000000000000) (4086615878167/20000000000000) (20433079422187/100000000000000) (23956222998667/25000000000000) (11978111605519/12500000000000) (11456222998667/12500000000000) (5728111605519/6250000000000) (625061879233/1562500000000) (40003960509611/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/32768) = (6743/16384) by norm_num] at h9
  have h10 := trig_dbl (6743/16384) (11456222998667/12500000000000) (5728111605519/6250000000000) (625061879233/1562500000000) (40003960509611/100000000000000) (83996829052919/100000000000000) (83996832167121/100000000000000) (33996829052919/50000000000000) (33996832167121/50000000000000) (73327086350941/100000000000000) (14665417629557/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/16384) = (6743/8192) by norm_num] at h10
  have h11 := trig_dbl (6743/8192) (33996829052919/50000000000000) (33996832167121/50000000000000) (73327086350941/100000000000000) (14665417629557/20000000000000) (9246275085227/20000000000000) (5778922986997/12500000000000) (-753724914773/10000000000000) (-471077013003/6250000000000) (49857768392431/50000000000000) (49857774181279/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/8192) = (6743/4096) by norm_num] at h11
  exact h11

theorem cs4_3 : ((-2692375077373/3125000000000) ≤ Real.cos (10687/4096) ∧ Real.cos (10687/4096) ≤ (-8615599050667/10000000000000)) ∧ ((25382784030147/50000000000000) ≤ Real.sin (10687/4096) ∧ Real.sin (10687/4096) ≤ (12691398241079/25000000000000)) := by
  have h0 := trig_base (10687/16777216) (99999979711877/100000000000000) (2499999492797/2500000000000) (31849739781/50000000000000) (12739895913/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (10687/16777216) (99999979711877/100000000000000) (2499999492797/2500000000000) (31849739781/50000000000000) (12739895913/20000000000000) (49999979711879/50000000000000) (19999991884753/20000000000000) (24999979711879/25000000000000) (9999991884753/10000000000000) (127398933277/100000000000000) (31849733321/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10687/16777216) = (10687/8388608) by norm_num] at h1
  have h2 := trig_dbl (10687/8388608) (24999979711879/25000000000000) (9999991884753/10000000000000) (127398933277/100000000000000) (31849733321/25000000000000) (99999837695097/100000000000000) (49999918847563/50000000000000) (49999837695097/50000000000000) (24999918847563/25000000000000) (254797659779/100000000000000) (127398829897/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10687/8388608) = (10687/4194304) by norm_num] at h2
  have h3 := trig_dbl (10687/4194304) (49999837695097/50000000000000) (24999918847563/25000000000000) (254797659779/100000000000000) (127398829897/50000000000000) (99999350781441/100000000000000) (49999675390779/50000000000000) (49999350781441/50000000000000) (24999675390779/25000000000000) (509593665361/100000000000000) (31849604087/6250000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10687/4194304) = (10687/2097152) by norm_num] at h3
  have h4 := trig_dbl (10687/2097152) (49999350781441/50000000000000) (24999675390779/25000000000000) (509593665361/100000000000000) (31849604087/6250000000000) (99997403142623/100000000000000) (24999350785773/25000000000000) (49997403142623/50000000000000) (12499350785773/12500000000000) (203834819443/20000000000000) (1592459527/156250000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10687/2097152) = (10687/1048576) by norm_num] at h4
  have h5 := trig_dbl (10687/1048576) (49997403142623/50000000000000) (12499350785773/12500000000000) (203834819443/20000000000000) (1592459527/156250000000) (49994806420119/50000000000000) (19997922568423/20000000000000) (24994806420119/25000000000000) (9997922568423/10000000000000) (2038242328439/100000000000000) (2038242328589/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10687/1048576) = (10687/524288) by norm_num] at h5
  have h6 := trig_dbl (10687/524288) (24994806420119/25000000000000) (9997922568423/10000000000000) (2038242328439/100000000000000) (2038242328589/100000000000000) (3998338227067/4000000000000) (49979227842091/50000000000000) (1998338227067/2000000000000) (24979227842091/25000000000000) (407563779493/10000000000000) (509454724423/12500000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10687/524288) = (10687/262144) by norm_num] at h6
  have h7 := trig_dbl (10687/262144) (1998338227067/2000000000000) (24979227842091/25000000000000) (407563779493/10000000000000) (509454724423/12500000000000) (24958472935983/25000000000000) (6239618235871/6250000000000) (12458472935983/12500000000000) (3114618235871/3125000000000) (8144502805287/100000000000000) (8144502807419/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10687/262144) = (10687/131072) by norm_num] at h7
  have h8 := trig_dbl (10687/131072) (12458472935983/12500000000000) (3114618235871/3125000000000) (8144502805287/100000000000000) (8144502807419/100000000000000) (99336670653837/100000000000000) (19867334154691/20000000000000) (49336670653837/50000000000000) (9867334154691/10000000000000) (1014680677767/6250000000000) (8117445429149/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10687/131072) = (10687/65536) by norm_num] at h8
  have h9 := trig_dbl (10687/65536) (49336670653837/50000000000000) (9867334154691/10000000000000) (1014680677767/6250000000000) (8117445429149/50000000000000) (97364282848207/100000000000000) (24341070830083/25000000000000) (47364282848207/50000000000000) (11841070830083/12500000000000) (32039018507393/100000000000000) (32039018612753/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10687/65536) = (10687/32768) by norm_num] at h9
  have h10 := trig_dbl (10687/32768) (47364282848207/50000000000000) (11841070830083/12500000000000) (32039018507393/100000000000000) (32039018612753/100000000000000) (44867505794499/50000000000000) (22433753344487/25000000000000) (19867505794499/25000000000000) (9933753344487/12500000000000) (15175051347631/25000000000000) (60700206195193/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10687/32768) = (10687/16384) by norm_num] at h10
  have h11 := trig_dbl (10687/16384) (19867505794499/25000000000000) (9933753344487/12500000000000) (15175051347631/25000000000000) (60700206195193/100000000000000) (7894355729889/12500000000000) (63154851525829/100000000000000) (1644355729889/6250000000000) (13154851525829/50000000000000) (96476934585881/100000000000000) (12059617526051/12500000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10687/16384) = (10687/8192) by norm_num] at h11
  have h12 := trig_dbl (10687/8192) (1644355729889/6250000000000) (13154851525829/50000000000000) (96476934585881/100000000000000) (12059617526051/12500000000000) (432624922627/6250000000000) (1384400949333/20000000000000) (-2692375077373/3125000000000) (-8615599050667/10000000000000) (25382784030147/50000000000000) (12691398241079/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10687/8192) = (10687/4096) by norm_num] at h12
  exact h12

theorem cs4_4 : ((112256636543/10000000000000) ≤ Real.cos (1597/1024) ∧ Real.cos (1597/1024) ≤ (280645401299/25000000000000)) ∧ ((49996845828781/50000000000000) ≤ Real.sin (1597/1024) ∧ Real.sin (1597/1024) ≤ (9999370126489/10000000000000)) := by
  have h0 := trig_base (1597/2097152) (24999992751301/25000000000000) (99999971005209/100000000000000) (76150886803/100000000000000) (76150886807/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1597/2097152) (24999992751301/25000000000000) (99999971005209/100000000000000) (76150886803/100000000000000) (76150886807/100000000000000) (6249996375651/6250000000000) (99999942010427/100000000000000) (3124996375651/3125000000000) (49999942010427/50000000000000) (76150864723/50000000000000) (30460345891/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/2097152) = (1597/1048576) by norm_num] at h1
  have h2 := trig_dbl (1597/1048576) (3124996375651/3125000000000) (49999942010427/50000000000000) (76150864723/50000000000000) (30460345891/20000000000000) (49999884020899/50000000000000) (99999768041843/100000000000000) (24999884020899/25000000000000) (49999768041843/50000000000000) (60920621123/20000000000000) (152301552817/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/1048576) = (1597/524288) by norm_num] at h2
  have h3 := trig_dbl (1597/524288) (24999884020899/25000000000000) (49999768041843/50000000000000) (60920621123/20000000000000) (152301552817/50000000000000) (781242751323/781250000000) (3999962886781/4000000000000) (390617751323/390625000000) (1999962886781/2000000000000) (304601692511/50000000000000) (304601692531/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/524288) = (1597/262144) by norm_num] at h3
  have h4 := trig_dbl (1597/262144) (390617751323/390625000000) (1999962886781/2000000000000) (304601692511/50000000000000) (304601692531/50000000000000) (9999628871181/10000000000000) (19999257742507/20000000000000) (4999628871181/5000000000000) (9999257742507/10000000000000) (60919208027/5000000000000) (609192080313/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/262144) = (1597/131072) by norm_num] at h4
  have h5 := trig_dbl (1597/131072) (4999628871181/5000000000000) (9999257742507/10000000000000) (60919208027/5000000000000) (609192080313/50000000000000) (49992577699093/50000000000000) (99985155401087/100000000000000) (24992577699093/25000000000000) (49985155401087/50000000000000) (243658745009/10000000000000) (1218293725149/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/131072) = (1597/65536) by norm_num] at h5
  have h6 := trig_dbl (1597/65536) (24992577699093/25000000000000) (49985155401087/50000000000000) (243658745009/10000000000000) (1218293725149/50000000000000) (1561572350113/1562500000000) (99940630418833/100000000000000) (780322350113/781250000000) (49940630418833/50000000000000) (60896601167/1250000000000) (243586404703/5000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/65536) = (1597/32768) by norm_num] at h6
  have h7 := trig_dbl (1597/32768) (780322350113/781250000000) (49940630418833/50000000000000) (60896601167/1250000000000) (243586404703/5000000000000) (99762662618869/100000000000000) (99762662665219/100000000000000) (49762662618869/50000000000000) (49762662665219/50000000000000) (48659434431/500000000000) (486594344493/5000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/32768) = (1597/16384) by norm_num] at h7
  have h8 := trig_dbl (1597/16384) (49762662618869/50000000000000) (49762662665219/50000000000000) (48659434431/500000000000) (486594344493/5000000000000) (3962116145471/4000000000000) (6190806488831/6250000000000) (1962116145471/2000000000000) (3065806488831/3125000000000) (9685692075259/50000000000000) (19371384175847/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/16384) = (1597/8192) by norm_num] at h8
  have h9 := trig_dbl (1597/8192) (1962116145471/2000000000000) (3065806488831/3125000000000) (9685692075259/50000000000000) (19371384175847/100000000000000) (96247494207949/100000000000000) (96247494932053/100000000000000) (46247494207949/50000000000000) (46247494932053/50000000000000) (9502226400463/25000000000000) (1187778306079/3125000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/8192) = (1597/4096) by norm_num] at h9
  have h10 := trig_dbl (1597/4096) (46247494207949/50000000000000) (46247494932053/50000000000000) (9502226400463/25000000000000) (1187778306079/3125000000000) (85553228820571/100000000000000) (85553231499611/100000000000000) (35553228820571/50000000000000) (35553231499611/50000000000000) (14062533133377/20000000000000) (70312667124213/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/4096) = (1597/2048) by norm_num] at h10
  have h11 := trig_dbl (1597/2048) (35553228820571/50000000000000) (35553231499611/50000000000000) (14062533133377/20000000000000) (70312667124213/100000000000000) (10112256636543/20000000000000) (25280645401299/50000000000000) (112256636543/10000000000000) (280645401299/25000000000000) (49996845828781/50000000000000) (9999370126489/10000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/2048) = (1597/1024) by norm_num] at h11
  exact h11

theorem cs4_5 : ((-39201367226407/50000000000000) ≤ Real.cos (10125/4096) ∧ Real.cos (10125/4096) ≤ (-39201361613153/50000000000000)) ∧ ((1939769561419/3125000000000) ≤ Real.sin (10125/4096) ∧ Real.sin (10125/4096) ≤ (62072644690061/100000000000000)) := by
  have h0 := trig_base (10125/16777216) (49999990894783/50000000000000) (781249857731/781250000000) (60349699171/100000000000000) (60349699173/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (10125/16777216) (49999990894783/50000000000000) (781249857731/781250000000) (60349699171/100000000000000) (60349699173/100000000000000) (19999992715827/20000000000000) (4999998178957/5000000000000) (9999992715827/10000000000000) (2499998178957/2500000000000) (60349688181/50000000000000) (120699376367/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10125/16777216) = (10125/8388608) by norm_num] at h1
  have h2 := trig_dbl (10125/8388608) (9999992715827/10000000000000) (2499998178957/2500000000000) (60349688181/50000000000000) (120699376367/100000000000000) (99999854316593/100000000000000) (49999927158307/50000000000000) (49999854316593/50000000000000) (24999927158307/25000000000000) (60349644221/25000000000000) (48279715379/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10125/8388608) = (10125/4194304) by norm_num] at h2
  have h3 := trig_dbl (10125/4194304) (49999854316593/50000000000000) (24999927158307/25000000000000) (60349644221/25000000000000) (48279715379/20000000000000) (4999970863361/5000000000000) (19999883453461/20000000000000) (2499970863361/2500000000000) (9999883453461/10000000000000) (482795747057/100000000000000) (12069893677/2500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10125/4194304) = (10125/2097152) by norm_num] at h3
  have h4 := trig_dbl (10125/2097152) (2499970863361/2500000000000) (9999883453461/10000000000000) (482795747057/100000000000000) (12069893677/2500000000000) (99997669082463/100000000000000) (24999417270701/25000000000000) (49997669082463/50000000000000) (12499417270701/12500000000000) (965580240477/100000000000000) (482790120263/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10125/2097152) = (10125/1048576) by norm_num] at h4
  have h5 := trig_dbl (10125/1048576) (49997669082463/50000000000000) (12499417270701/12500000000000) (965580240477/100000000000000) (482790120263/50000000000000) (99990676547179/100000000000000) (99990676548543/100000000000000) (49990676547179/50000000000000) (49990676548543/50000000000000) (1931070453437/100000000000000) (1931070453549/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10125/1048576) = (10125/524288) by norm_num] at h5
  have h6 := trig_dbl (10125/524288) (49990676547179/50000000000000) (49990676548543/50000000000000) (1931070453437/100000000000000) (1931070453549/100000000000000) (49981354832893/50000000000000) (49981354835621/50000000000000) (24981354832893/25000000000000) (24981354835621/25000000000000) (3861420737103/100000000000000) (3861420737433/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10125/524288) = (10125/262144) by norm_num] at h6
  have h7 := trig_dbl (10125/262144) (24981354832893/25000000000000) (24981354835621/25000000000000) (3861420737103/100000000000000) (3861420737433/100000000000000) (19970178857181/20000000000000) (99850894307713/100000000000000) (9970178857181/10000000000000) (49850894307713/50000000000000) (1929270431853/25000000000000) (1929270432229/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10125/262144) = (10125/131072) by norm_num] at h7
  have h8 := trig_dbl (10125/131072) (9970178857181/10000000000000) (49850894307713/50000000000000) (1929270431853/25000000000000) (1929270432229/25000000000000) (99404466444179/100000000000000) (99404466531151/100000000000000) (49404466444179/50000000000000) (49404466531151/50000000000000) (3847034253889/25000000000000) (15388137025287/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10125/131072) = (10125/65536) by norm_num] at h8
  have h9 := trig_dbl (10125/65536) (49404466444179/50000000000000) (49404466531151/50000000000000) (3847034253889/25000000000000) (15388137025287/100000000000000) (1220400652317/1250000000000) (19526410505821/20000000000000) (595400652317/625000000000) (9526410505821/10000000000000) (15204853976469/50000000000000) (30409708025703/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10125/65536) = (10125/32768) by norm_num] at h9
  have h10 := trig_dbl (10125/32768) (595400652317/625000000000) (9526410505821/10000000000000) (15204853976469/50000000000000) (30409708025703/100000000000000) (45376247907777/50000000000000) (90752497125417/100000000000000) (20376247907777/25000000000000) (40752497125417/50000000000000) (11587814369247/20000000000000) (28969536201501/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10125/32768) = (10125/16384) by norm_num] at h10
  have h11 := trig_dbl (10125/16384) (20376247907777/25000000000000) (40752497125417/50000000000000) (11587814369247/20000000000000) (28969536201501/50000000000000) (66430636607869/100000000000000) (13286128175657/20000000000000) (16430636607869/50000000000000) (3286128175657/10000000000000) (9444647131883/10000000000000) (94446475262107/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10125/16384) = (10125/8192) by norm_num] at h11
  have h12 := trig_dbl (10125/8192) (16430636607869/50000000000000) (3286128175657/10000000000000) (9444647131883/10000000000000) (94446475262107/100000000000000) (10798632773593/100000000000000) (10798638386847/100000000000000) (-39201367226407/50000000000000) (-39201361613153/50000000000000) (1939769561419/3125000000000) (62072644690061/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10125/8192) = (10125/4096) by norm_num] at h12
  exact h12

theorem rcband_4_b0 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (2) ≤ s.im) (h4 : s.im ≤ (9/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (5/8) (2) (9/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (2) (9/4) (6033/4096) (3467230647/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (6033/4096) _ _ _ _ (3467230647/40000000000) cs4_0.1 cs4_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (329509/1000000) (472023/500000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (137867/80000) (16004301/8000000) (4052141/4000000) (4853673/4000000) (3811604087/200000000000) (115046766211/125000000000) (609146384349/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (2) (9/4) (4781/2048) (68702497/500000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (4781/2048) _ _ _ _ (68702497/500000000) cs4_1.1 cs4_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (329509/1000000) (472023/500000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (180157028993/100000000000) (982394589627/500000000000) (-553645060547/250000000000) (-133181949/64000000) (-814391950367/500000000000) (-475970586673/250000000000) (-254948226913/125000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (329509/1000000) (472023/500000) (58579613809/200000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (9/4) (577350271/1000000000) (58579613809/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcband_4_b1 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (9/4) ≤ s.im) (h4 : s.im ≤ (5/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (5/8) (9/4) (5/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (9/4) (5/2) (6743/4096) (866590787/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (6743/4096) _ _ _ _ (866590787/10000000000) cs4_2.1 cs4_2.2 hx2.1 hx2.2
  have t2 := tproj_lb (228453/1000000) (243363/250000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (4152081/2000000) (18783681/8000000) (703251/800000) (2115717/2000000) (-47555458221/125000000000) (8003842823/10000000000) (34037225063/125000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (9/4) (5/2) (10687/4096) (219839781/1600000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (10687/4096) _ _ _ _ (219839781/1600000000) cs4_3.1 cs4_3.2 hx3.1 hx3.2
  have t3 := tproj_lb (228453/1000000) (243363/250000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (841065395833/500000000000) (184262574349/100000000000) (-149606071/64000000) (-276462298177/125000000000) (-184070920613/100000000000) (-301575821037/200000000000) (-966654184503/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (228453/1000000) (243363/250000) (207514965749/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (5/2) (577350271/1000000000) (207514965749/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcband_4_b2 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (2) ≤ s.im) (h4 : s.im ≤ (9/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (5/8) (3/4) (2) (9/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (2) (9/4) (6033/4096) (3467230647/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (6033/4096) _ _ _ _ (3467230647/40000000000) cs4_0.1 cs4_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (370463/1000000) (928739/1000000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (2749687/1600000) (1997047/1000000) (3892443/4000000) (9454551/8000000) (237564061/12500000000) (442050737929/500000000000) (107398079249/200000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (2) (9/4) (4781/2048) (68702497/500000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (4781/2048) _ _ _ _ (68702497/500000000) cs4_1.1 cs4_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (370463/1000000) (928739/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (1929057112413/1000000000000) (2095843543403/1000000000000) (-1093242950521/500000000000) (-204708019401/100000000000) (-1737426212439/1000000000000) (-234966192971/125000000000) (-72815932941/40000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (370463/1000000) (928739/1000000) (10878661193/25000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (5/8) (3/4) (9/4) (125816971/250000000) (10878661193/25000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcband_4_b3 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (9/4) ≤ s.im) (h4 : s.im ≤ (5/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (5/8) (3/4) (9/4) (5/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (9/4) (5/2) (6743/4096) (866590787/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (6743/4096) _ _ _ _ (866590787/10000000000) cs4_2.1 cs4_2.2 hx2.1 hx2.2
  have t2 := tproj_lb (68197/250000) (961969/1000000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (8248539/4000000) (4673451/2000000) (3417061/4000000) (8341667/8000000) (-378623301839/1000000000000) (777805340073/1000000000000) (9494202377/40000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (9/4) (5/2) (10687/4096) (219839781/1600000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (10687/4096) _ _ _ _ (219839781/1600000000) cs4_3.1 cs4_3.2 hx3.1 hx3.2
  have t3 := tproj_lb (68197/250000) (961969/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (363065429861/200000000000) (247543358507/125000000000) (-2314224916667/1000000000000) (-2181809680989/1000000000000) (-989143542643/500000000000) (-298560837653/200000000000) (-1746888760411/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (68197/250000) (961969/1000000) (276300524507/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (5/8) (3/4) (5/2) (125816971/250000000) (276300524507/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcband_4_b4 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (7/8)) (h3 : (2) ≤ s.im) (h4 : s.im ≤ (5/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (3/4) (7/8) (2) (5/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (2) (5/2) (1597/1024) (346595279/2000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1597/1024) _ _ _ _ (346595279/2000000000) cs4_4.1 cs4_4.2 hx2.1 hx2.2
  have t2 := tproj_lb (361101/1000000) (932419/1000000) 2 (s.re - 1) s.im s.re s.im (109050773/200000000) (594603559/1000000000) _ _ _ _ (7098251/4000000) (18287279/8000000) (1342007/1600000) (4543429/4000000) (-370481930047/1000000000000) (346673655097/500000000000) (176043596399/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (2) (5/2) (10125/4096) (10987970061/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (10125/4096) _ _ _ _ (10987970061/40000000000) cs4_5.1 cs4_5.2 hx3.1 hx3.2
  have t3 := tproj_lb (361101/1000000) (932419/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (76480179/200000000) (438691339/1000000000) _ _ _ _ (1931913022569/1000000000000) (1116800999349/500000000000) (-226141424783/100000000000) (-6386832449/3125000000) (-118238692051/50000000000) (-2024928432293/1000000000000) (-481431092023/250000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (361101/1000000) (932419/1000000) (24881978307/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (3/4) (7/8) (5/2) (438691339/1000000000) (24881978307/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcband_4_b5 (s : ℂ) (h1 : (7/8) ≤ s.re) (h2 : s.re ≤ (1)) (h3 : (2) ≤ s.im) (h4 : s.im ≤ (5/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (7/8) (1) (2) (5/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (2) (5/2) (1597/1024) (346595279/2000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1597/1024) _ _ _ _ (346595279/2000000000) cs4_4.1 cs4_4.2 hx2.1 hx2.2
  have t2 := tproj_lb (99659/250000) (917/1000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (136313467/250000000) _ _ _ _ (3568341/2000000) (917/400) (99659/125000) (222243/200000) (-371550004627/1000000000000) (41191021857/62500000000) (71876586127/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (2) (5/2) (10125/4096) (10987970061/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (10125/4096) _ _ _ _ (10987970061/40000000000) cs4_5.1 cs4_5.2 hx3.1 hx3.2
  have t3 := tproj_lb (99659/250000) (917/1000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (191200449/500000000) _ _ _ _ (2055782810763/1000000000000) (2361545666667/1000000000000) (-1116932638889/500000000000) (-12836621/6400000) (-500046241019/200000000000) (-62508136767/31250000000) (-1720992022261/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (99659/250000) (917/1000) (206931649993/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (7/8) (1) (5/2) (191200449/500000000) (206931649993/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

set_option maxHeartbeats 8000000 in
theorem rcband_4 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ 1) (h3 : (2) ≤ s.im) (h4 : s.im ≤ (5/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  rcases le_total s.re (3/4) with hh | hh
  · 
    rcases le_total s.re (5/8) with hh | hh
    · 
      rcases le_total s.im (9/4) with hh | hh
      · 
        exact rcband_4_b0 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
      · 
        exact rcband_4_b1 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
    · 
      rcases le_total s.im (9/4) with hh | hh
      · 
        exact rcband_4_b2 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
      · 
        exact rcband_4_b3 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
  · 
    rcases le_total s.re (7/8) with hh | hh
    · 
      exact rcband_4_b4 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
    · 
      exact rcband_4_b5 s (by linarith) (by linarith) (by linarith) (by linarith) hs1

end EM

#print axioms EM.rcband_4
