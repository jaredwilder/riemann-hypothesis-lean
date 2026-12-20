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

theorem cs10_0_0 : ((6226540701769/6250000000000) ≤ Real.cos (355/4096) ∧ Real.cos (355/4096) ≤ (49812325652337/50000000000000)) ∧ ((1731229131017/20000000000000) ≤ Real.sin (355/4096) ∧ Real.sin (355/4096) ≤ (8656145657793/100000000000000)) := by
  have h0 := trig_base (355/524288) (12499997134523/12500000000000) (24999994269047/25000000000000) (67710871289/100000000000000) (16927717823/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (355/524288) (12499997134523/12500000000000) (24999994269047/25000000000000) (67710871289/100000000000000) (16927717823/25000000000000) (99999954152373/100000000000000) (49999977076191/50000000000000) (49999954152373/50000000000000) (24999977076191/25000000000000) (67710855767/50000000000000) (135421711541/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/524288) = (355/262144) by norm_num] at h1
  have h2 := trig_dbl (355/262144) (49999954152373/50000000000000) (24999977076191/25000000000000) (67710855767/50000000000000) (135421711541/100000000000000) (12499977076197/12500000000000) (99999816609613/100000000000000) (6249977076197/6250000000000) (49999816609613/50000000000000) (270843174717/100000000000000) (67710793683/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/262144) = (355/131072) by norm_num] at h2
  have h3 := trig_dbl (355/131072) (6249977076197/6250000000000) (49999816609613/50000000000000) (270843174717/100000000000000) (67710793683/25000000000000) (99999266439649/100000000000000) (49999633219899/50000000000000) (49999266439649/50000000000000) (24999633219899/25000000000000) (67710545329/12500000000000) (541684362663/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/131072) = (355/65536) by norm_num] at h3
  have h4 := trig_dbl (355/65536) (49999266439649/50000000000000) (24999633219899/25000000000000) (67710545329/12500000000000) (541684362663/100000000000000) (2499926644503/2500000000000) (99997065780717/100000000000000) (1249926644503/1250000000000) (49997065780717/50000000000000) (1083352830937/100000000000000) (1083352831003/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/65536) = (355/32768) by norm_num] at h4
  have h5 := trig_dbl (355/32768) (1249926644503/1250000000000) (49997065780717/50000000000000) (1083352830937/100000000000000) (1083352831003/100000000000000) (19997652692973/20000000000000) (49994131733627/50000000000000) (9997652692973/10000000000000) (24994131733627/25000000000000) (2166578510057/100000000000000) (270822313777/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/32768) = (355/16384) by norm_num] at h5
  have h6 := trig_dbl (355/16384) (9997652692973/10000000000000) (24994131733627/25000000000000) (2166578510057/100000000000000) (270822313777/12500000000000) (9995305936931/10000000000000) (19990611875773/20000000000000) (4995305936931/5000000000000) (9990611875773/10000000000000) (4332139895121/100000000000000) (4332139895647/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/16384) = (355/8192) by norm_num] at h6
  have h7 := trig_dbl (355/8192) (4995305936931/5000000000000) (9990611875773/10000000000000) (4332139895121/100000000000000) (4332139895647/100000000000000) (12476540701769/12500000000000) (99812325652337/100000000000000) (6226540701769/6250000000000) (49812325652337/50000000000000) (1731229131017/20000000000000) (8656145657793/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/8192) = (355/4096) by norm_num] at h7
  exact h7

theorem cs10_0_1 : ((3095630851043/3125000000000) ≤ Real.cos (281/2048) ∧ Real.cos (281/2048) ≤ (247650468519/250000000000)) ∧ ((13677693160267/100000000000000) ≤ Real.sin (281/2048) ∧ Real.sin (281/2048) ≤ (13677693169013/100000000000000)) := by
  have h0 := trig_base (281/524288) (99999985637077/100000000000000) (99999985637079/100000000000000) (10719298803/20000000000000) (53596494017/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (281/524288) (99999985637077/100000000000000) (99999985637079/100000000000000) (10719298803/20000000000000) (53596494017/100000000000000) (24999992818539/25000000000000) (99999971274161/100000000000000) (12499992818539/12500000000000) (49999971274161/50000000000000) (107192972633/100000000000000) (53596486319/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(281/524288) = (281/262144) by norm_num] at h1
  have h2 := trig_dbl (281/262144) (12499992818539/12500000000000) (49999971274161/50000000000000) (107192972633/100000000000000) (53596486319/50000000000000) (99999885096657/100000000000000) (49999942548339/50000000000000) (49999885096657/50000000000000) (24999942548339/25000000000000) (214385822097/100000000000000) (53596455527/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(281/262144) = (281/131072) by norm_num] at h2
  have h3 := trig_dbl (281/131072) (49999885096657/50000000000000) (24999942548339/25000000000000) (214385822097/100000000000000) (53596455527/25000000000000) (24999885096789/25000000000000) (99999540387241/100000000000000) (12499885096789/12500000000000) (49999540387241/50000000000000) (13399083089/3125000000000) (428770658871/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(281/131072) = (281/65536) by norm_num] at h3
  have h4 := trig_dbl (281/65536) (12499885096789/12500000000000) (49999540387241/50000000000000) (13399083089/3125000000000) (428770658871/100000000000000) (99998161557073/100000000000000) (49999080778707/50000000000000) (49998161557073/50000000000000) (24999080778707/25000000000000) (171506686991/20000000000000) (214383358751/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(281/65536) = (281/32768) by norm_num] at h4
  have h5 := trig_dbl (281/32768) (49998161557073/50000000000000) (24999080778707/25000000000000) (171506686991/20000000000000) (214383358751/25000000000000) (49996323181743/50000000000000) (99992646364851/100000000000000) (24996323181743/25000000000000) (49992646364851/50000000000000) (857501904429/50000000000000) (1715003808969/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(281/32768) = (281/16384) by norm_num] at h5
  have h6 := trig_dbl (281/16384) (24996323181743/25000000000000) (49992646364851/50000000000000) (857501904429/50000000000000) (1715003808969/100000000000000) (49985293808491/50000000000000) (49985293811221/50000000000000) (24985293808491/25000000000000) (24985293811221/25000000000000) (342950315713/10000000000000) (3429503157447/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(281/16384) = (281/8192) by norm_num] at h6
  have h7 := trig_dbl (281/8192) (24985293808491/25000000000000) (24985293811221/25000000000000) (342950315713/10000000000000) (3429503157447/100000000000000) (49941192535729/50000000000000) (99882385093287/100000000000000) (24941192535729/25000000000000) (49882385093287/50000000000000) (6854971519843/100000000000000) (3427485760613/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(281/8192) = (281/4096) by norm_num] at h7
  have h8 := trig_dbl (281/4096) (24941192535729/25000000000000) (49882385093287/50000000000000) (6854971519843/100000000000000) (3427485760613/50000000000000) (6220630851043/6250000000000) (497650468519/500000000000) (3095630851043/3125000000000) (247650468519/250000000000) (13677693160267/100000000000000) (13677693169013/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(281/4096) = (281/2048) by norm_num] at h8
  exact h8

theorem cs10_0_2 : ((48319373200743/50000000000000) ≤ Real.cos (1065/4096) ∧ Real.cos (1065/4096) ≤ (24159686708391/25000000000000)) ∧ ((25708998896953/100000000000000) ≤ Real.sin (1065/4096) ∧ Real.sin (1065/4096) ≤ (25708998936079/100000000000000)) := by
  have h0 := trig_base (1065/2097152) (49999993552677/50000000000000) (19999997421071/20000000000000) (10156631033/20000000000000) (50783155167/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1065/2097152) (49999993552677/50000000000000) (19999997421071/20000000000000) (10156631033/20000000000000) (50783155167/100000000000000) (99999974210709/100000000000000) (12499996776339/12500000000000) (49999974210709/50000000000000) (6249996776339/6250000000000) (101566297233/100000000000000) (50783148619/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/2097152) = (1065/1048576) by norm_num] at h1
  have h2 := trig_dbl (1065/1048576) (49999974210709/50000000000000) (6249996776339/6250000000000) (101566297233/100000000000000) (50783148619/50000000000000) (49999948421431/50000000000000) (799999174743/800000000000) (24999948421431/25000000000000) (399999174743/400000000000) (203132489693/100000000000000) (25391561213/12500000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/1048576) = (1065/524288) by norm_num] at h2
  have h3 := trig_dbl (1065/524288) (24999948421431/25000000000000) (399999174743/400000000000) (203132489693/100000000000000) (25391561213/12500000000000) (99999587371873/100000000000000) (49999793685963/50000000000000) (49999587371873/50000000000000) (24999793685963/25000000000000) (406264141203/100000000000000) (203132070613/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/524288) = (1065/262144) by norm_num] at h3
  have h4 := trig_dbl (1065/262144) (49999587371873/50000000000000) (24999793685963/25000000000000) (406264141203/100000000000000) (203132070613/50000000000000) (49999174747151/50000000000000) (19999669898903/20000000000000) (24999174747151/25000000000000) (9999669898903/10000000000000) (162504315393/20000000000000) (812521577013/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/262144) = (1065/131072) by norm_num] at h4
  have h5 := trig_dbl (1065/131072) (24999174747151/25000000000000) (9999669898903/10000000000000) (162504315393/20000000000000) (812521577013/100000000000000) (49996699043087/50000000000000) (99993398087027/100000000000000) (24996699043087/25000000000000) (49993398087027/50000000000000) (162498951107/10000000000000) (812494755587/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/131072) = (1065/65536) by norm_num] at h5
  have h6 := trig_dbl (1065/65536) (24996699043087/25000000000000) (49993398087027/50000000000000) (162498951107/10000000000000) (812494755587/50000000000000) (49986797044053/50000000000000) (99973594091519/100000000000000) (24986797044053/25000000000000) (49973594091519/50000000000000) (3249549900511/100000000000000) (129981996031/4000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/65536) = (1065/32768) by norm_num] at h6
  have h7 := trig_dbl (1065/32768) (24986797044053/25000000000000) (49973594091519/50000000000000) (3249549900511/100000000000000) (129981996031/4000000000000) (99894404243311/100000000000000) (99894404256957/100000000000000) (49894404243311/50000000000000) (49894404256957/50000000000000) (6495667507887/100000000000000) (6495667508859/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/32768) = (1065/16384) by norm_num] at h7
  have h8 := trig_dbl (1065/16384) (49894404243311/50000000000000) (49894404256957/50000000000000) (6495667507887/100000000000000) (6495667508859/100000000000000) (99578062991797/100000000000000) (49789031523133/50000000000000) (49578062991797/50000000000000) (24789031523133/25000000000000) (6481949209373/50000000000000) (1620487303029/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/16384) = (1065/8192) by norm_num] at h8
  have h9 := trig_dbl (1065/8192) (49578062991797/50000000000000) (24789031523133/25000000000000) (6481949209373/50000000000000) (1620487303029/12500000000000) (98319373200743/100000000000000) (49159686708391/50000000000000) (48319373200743/50000000000000) (24159686708391/25000000000000) (25708998896953/100000000000000) (25708998936079/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/8192) = (1065/4096) by norm_num] at h9
  exact h9

theorem cs10_0_3 : ((45818785830807/50000000000000) ≤ Real.cos (1687/4096) ∧ Real.cos (1687/4096) ≤ (11454696638197/12500000000000)) ∧ ((10007981931737/25000000000000) ≤ Real.sin (1687/4096) ∧ Real.sin (1687/4096) ≤ (8006385586181/20000000000000)) := by
  have h0 := trig_base (1687/2097152) (24999991911269/25000000000000) (99999967645081/100000000000000) (8044241991/10000000000000) (20110604979/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1687/2097152) (24999991911269/25000000000000) (99999967645081/100000000000000) (8044241991/10000000000000) (20110604979/25000000000000) (49999967645081/50000000000000) (99999935290173/100000000000000) (24999967645081/25000000000000) (49999935290173/50000000000000) (32176957553/20000000000000) (80442393889/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/2097152) = (1687/1048576) by norm_num] at h1
  have h2 := trig_dbl (1687/1048576) (24999967645081/25000000000000) (49999935290173/50000000000000) (32176957553/20000000000000) (80442393889/50000000000000) (19999948232163/20000000000000) (4999987058043/5000000000000) (9999948232163/10000000000000) (2499987058043/2500000000000) (40221144887/12500000000000) (321769159123/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/1048576) = (1687/524288) by norm_num] at h2
  have h3 := trig_dbl (1687/524288) (9999948232163/10000000000000) (2499987058043/2500000000000) (40221144887/12500000000000) (321769159123/100000000000000) (99998964645939/100000000000000) (2499974116153/2500000000000) (49998964645939/50000000000000) (1249974116153/1250000000000) (643534986733/100000000000000) (160883746697/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/524288) = (1687/262144) by norm_num] at h3
  have h4 := trig_dbl (1687/262144) (49998964645939/50000000000000) (1249974116153/1250000000000) (643534986733/100000000000000) (160883746697/25000000000000) (49997929313317/50000000000000) (99995858627359/100000000000000) (24997929313317/25000000000000) (49995858627359/50000000000000) (1287043322003/100000000000000) (1287043322119/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/262144) = (1687/131072) by norm_num] at h4
  have h5 := trig_dbl (1687/131072) (24997929313317/25000000000000) (49995858627359/50000000000000) (1287043322003/100000000000000) (1287043322119/100000000000000) (49991717596287/50000000000000) (3999337407819/4000000000000) (24991717596287/25000000000000) (1999337407819/2000000000000) (160867089933/6250000000000) (1286936719599/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/131072) = (1687/65536) by norm_num] at h5
  have h6 := trig_dbl (1687/65536) (24991717596287/25000000000000) (1999337407819/2000000000000) (160867089933/6250000000000) (1286936719599/50000000000000) (99933751746009/100000000000000) (9993375175761/10000000000000) (49933751746009/50000000000000) (4993375175761/5000000000000) (5146041449141/100000000000000) (5146041449981/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/65536) = (1687/32768) by norm_num] at h6
  have h7 := trig_dbl (1687/32768) (49933751746009/50000000000000) (4993375175761/5000000000000) (5146041449141/100000000000000) (5146041449981/100000000000000) (49867591268641/50000000000000) (797881460669/800000000000) (24867591268641/25000000000000) (397881460669/400000000000) (10278446247843/100000000000000) (10278446251909/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/32768) = (1687/16384) by norm_num] at h7
  have h8 := trig_dbl (1687/16384) (24867591268641/25000000000000) (397881460669/400000000000) (10278446247843/100000000000000) (10278446251909/100000000000000) (9894353528067/10000000000000) (98943535465061/100000000000000) (4894353528067/5000000000000) (48943535465061/50000000000000) (5112004003361/25000000000000) (20448016040587/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/16384) = (1687/8192) by norm_num] at h8
  have h9 := trig_dbl (1687/8192) (4894353528067/5000000000000) (48943535465061/50000000000000) (5112004003361/25000000000000) (20448016040587/100000000000000) (95818785830807/100000000000000) (23954696638197/25000000000000) (45818785830807/50000000000000) (11454696638197/12500000000000) (10007981931737/25000000000000) (8006385586181/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/8192) = (1687/4096) by norm_num] at h9
  exact h9

theorem cs10_0_4 : ((12312677830903/12500000000000) ≤ Real.cos (355/2048) ∧ Real.cos (355/2048) ≤ (49250711475779/50000000000000)) ∧ ((2155913729673/12500000000000) ≤ Real.sin (355/2048) ∧ Real.sin (355/2048) ≤ (8623654928001/50000000000000)) := by
  have h := trig_dbl (355/4096) (6226540701769/6250000000000) (49812325652337/50000000000000) (1731229131017/20000000000000) (8656145657793/100000000000000) (24812677830903/25000000000000) (99250711475779/100000000000000) (12312677830903/12500000000000) (49250711475779/50000000000000) (2155913729673/12500000000000) (8623654928001/50000000000000) cs10_0_0.1 cs10_0_0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/4096) = (355/2048) by norm_num] at h
  exact h

theorem cs10_0_5 : ((9625179526211/10000000000000) ≤ Real.cos (1125/4096) ∧ Real.cos (1125/4096) ≤ (1503934311757/1562500000000)) ∧ ((27121796692021/100000000000000) ≤ Real.sin (1125/4096) ∧ Real.sin (1125/4096) ≤ (1695112297319/6250000000000)) := by
  have h0 := trig_base (1125/2097152) (99999985611509/100000000000000) (99999985611511/100000000000000) (13411044431/25000000000000) (26822088863/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1125/2097152) (99999985611509/100000000000000) (99999985611511/100000000000000) (13411044431/25000000000000) (26822088863/50000000000000) (4999998561151/5000000000000) (3999998848921/4000000000000) (2499998561151/2500000000000) (1999998848921/2000000000000) (10728834001/10000000000000) (21457668003/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/2097152) = (1125/1048576) by norm_num] at h1
  have h2 := trig_dbl (1125/1048576) (2499998561151/2500000000000) (1999998848921/2000000000000) (10728834001/10000000000000) (21457668003/20000000000000) (99999884892113/100000000000000) (49999942446067/50000000000000) (49999884892113/50000000000000) (24999942446067/25000000000000) (107288278261/50000000000000) (214576556533/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/1048576) = (1125/524288) by norm_num] at h2
  have h3 := trig_dbl (1125/524288) (49999884892113/50000000000000) (24999942446067/25000000000000) (107288278261/50000000000000) (214576556533/100000000000000) (99999539568981/100000000000000) (49999769784533/50000000000000) (49999539568981/50000000000000) (24999769784533/25000000000000) (85830425013/20000000000000) (429152125089/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/524288) = (1125/262144) by norm_num] at h3
  have h4 := trig_dbl (1125/262144) (49999539568981/50000000000000) (24999769784533/25000000000000) (85830425013/20000000000000) (429152125089/100000000000000) (99998158284403/100000000000000) (12499769785593/12500000000000) (49998158284403/50000000000000) (6249769785593/6250000000000) (858296346331/100000000000000) (429148173191/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/262144) = (1125/131072) by norm_num] at h4
  have h5 := trig_dbl (1125/131072) (49998158284403/50000000000000) (6249769785593/6250000000000) (858296346331/100000000000000) (429148173191/50000000000000) (12499079159161/12500000000000) (99992633274653/100000000000000) (6249079159161/6250000000000) (49992633274653/50000000000000) (1716529463151/100000000000000) (343305892653/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/131072) = (1125/65536) by norm_num] at h5
  have h6 := trig_dbl (1125/65536) (6249079159161/6250000000000) (49992633274653/50000000000000) (1716529463151/100000000000000) (343305892653/20000000000000) (49985267631949/50000000000000) (49985267634679/50000000000000) (24985267631949/25000000000000) (24985267634679/25000000000000) (858138279541/25000000000000) (1716276559243/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/65536) = (1125/32768) by norm_num] at h6
  have h7 := trig_dbl (1125/32768) (24985267631949/25000000000000) (24985267634679/25000000000000) (858138279541/25000000000000) (1716276559243/50000000000000) (49941087891209/50000000000000) (99882175804247/100000000000000) (24941087891209/25000000000000) (49882175804247/50000000000000) (428816291591/6250000000000) (137221213337/2000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/32768) = (1125/16384) by norm_num] at h7
  have h8 := trig_dbl (1125/16384) (24941087891209/25000000000000) (49882175804247/50000000000000) (428816291591/6250000000000) (137221213337/2000000000000) (99529258431521/100000000000000) (99529258518633/100000000000000) (49529258431521/50000000000000) (49529258518633/50000000000000) (3422446341681/25000000000000) (13689785375497/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/16384) = (1125/8192) by norm_num] at h8
  have h9 := trig_dbl (1125/8192) (49529258431521/50000000000000) (49529258518633/50000000000000) (3422446341681/25000000000000) (13689785375497/100000000000000) (19625179526211/20000000000000) (3066434311757/3125000000000) (9625179526211/10000000000000) (1503934311757/1562500000000) (27121796692021/100000000000000) (1695112297319/6250000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/8192) = (1125/4096) by norm_num] at h9
  exact h9

theorem cs10_0_6 : ((22691669368059/25000000000000) ≤ Real.cos (887/2048) ∧ Real.cos (887/2048) ≤ (4538333958297/5000000000000)) ∧ ((20984577515337/50000000000000) ≤ Real.sin (887/2048) ∧ Real.sin (887/2048) ≤ (41969155281779/100000000000000)) := by
  have h0 := trig_base (887/1048576) (19999992844377/20000000000000) (99999964221891/100000000000000) (42295450887/50000000000000) (4229545089/5000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (887/1048576) (19999992844377/20000000000000) (99999964221891/100000000000000) (42295450887/50000000000000) (4229545089/5000000000000) (49999964221891/50000000000000) (19999985688759/20000000000000) (24999964221891/25000000000000) (9999985688759/10000000000000) (169181743017/100000000000000) (16918174303/10000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(887/1048576) = (887/524288) by norm_num] at h1
  have h2 := trig_dbl (887/524288) (24999964221891/25000000000000) (9999985688759/10000000000000) (169181743017/100000000000000) (16918174303/10000000000000) (24999928443833/25000000000000) (19999942755077/20000000000000) (12499928443833/12500000000000) (9999942755077/10000000000000) (338363001793/100000000000000) (16918150091/5000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(887/524288) = (887/262144) by norm_num] at h2
  have h3 := trig_dbl (887/262144) (12499928443833/12500000000000) (9999942755077/10000000000000) (338363001793/100000000000000) (16918150091/5000000000000) (24999713776151/25000000000000) (99998855104817/100000000000000) (12499713776151/12500000000000) (49998855104817/50000000000000) (84590266209/12500000000000) (10573783277/1562500000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(887/262144) = (887/131072) by norm_num] at h3
  have h4 := trig_dbl (887/131072) (12499713776151/12500000000000) (49998855104817/50000000000000) (84590266209/12500000000000) (10573783277/1562500000000) (99995420470847/100000000000000) (999954204717/1000000000000) (49995420470847/50000000000000) (499954204717/500000000000) (1353413268301/100000000000000) (67670663421/5000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(887/131072) = (887/65536) by norm_num] at h4
  have h5 := trig_dbl (887/65536) (49995420470847/50000000000000) (499954204717/500000000000) (1353413268301/100000000000000) (67670663421/5000000000000) (99981682722271/100000000000000) (24995420681421/25000000000000) (49981682722271/50000000000000) (12495420681421/12500000000000) (2706578616781/100000000000000) (1353289308533/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(887/65536) = (887/32768) by norm_num] at h5
  have h6 := trig_dbl (887/32768) (49981682722271/50000000000000) (12495420681421/12500000000000) (2706578616781/100000000000000) (1353289308533/50000000000000) (9992674430999/10000000000000) (49963372161819/50000000000000) (4992674430999/5000000000000) (24963372161819/25000000000000) (5411174147473/100000000000000) (5411174148413/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(887/32768) = (887/16384) by norm_num] at h6
  have h7 := trig_dbl (887/16384) (4992674430999/5000000000000) (24963372161819/25000000000000) (5411174147473/100000000000000) (5411174148413/100000000000000) (24926797973951/25000000000000) (99707191950317/100000000000000) (12426797973951/12500000000000) (49707191950317/50000000000000) (2701623080777/25000000000000) (540324616397/5000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(887/16384) = (887/8192) by norm_num] at h7
  have h8 := trig_dbl (887/8192) (12426797973951/12500000000000) (49707191950317/50000000000000) (2701623080777/25000000000000) (540324616397/5000000000000) (98832197046651/100000000000000) (98832197263427/100000000000000) (48832197046651/50000000000000) (48832197263427/50000000000000) (2148641550501/10000000000000) (10743207769091/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(887/8192) = (887/4096) by norm_num] at h8
  have h9 := trig_dbl (887/4096) (48832197046651/50000000000000) (48832197263427/50000000000000) (2148641550501/10000000000000) (10743207769091/50000000000000) (47691669368059/50000000000000) (9538333958297/10000000000000) (22691669368059/25000000000000) (4538333958297/5000000000000) (20984577515337/50000000000000) (41969155281779/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(887/4096) = (887/2048) by norm_num] at h9
  exact h9

theorem cs10_0_7 : ((2417044642753/3125000000000) ≤ Real.cos (703/1024) ∧ Real.cos (703/1024) ≤ (1933635802917/2500000000000)) ∧ ((63385204989339/100000000000000) ≤ Real.sin (703/1024) ∧ Real.sin (703/1024) ≤ (63385205831813/100000000000000)) := by
  have h0 := trig_base (703/1048576) (3999999101039/4000000000000) (49999988762989/50000000000000) (67043299419/100000000000000) (33521649711/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (703/1048576) (3999999101039/4000000000000) (49999988762989/50000000000000) (67043299419/100000000000000) (33521649711/50000000000000) (19999991010391/20000000000000) (49999977525981/50000000000000) (9999991010391/10000000000000) (24999977525981/25000000000000) (134086568703/100000000000000) (13408656871/10000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(703/1048576) = (703/524288) by norm_num] at h1
  have h2 := trig_dbl (703/524288) (9999991010391/10000000000000) (24999977525981/25000000000000) (134086568703/100000000000000) (13408656871/10000000000000) (999998202079/1000000000000) (99999820207929/100000000000000) (499998202079/500000000000) (49999820207929/50000000000000) (33521612041/12500000000000) (268172896343/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(703/524288) = (703/262144) by norm_num] at h2
  have h3 := trig_dbl (703/262144) (499998202079/500000000000) (49999820207929/50000000000000) (33521612041/12500000000000) (268172896343/100000000000000) (99999280832893/100000000000000) (9999928083301/10000000000000) (49999280832893/50000000000000) (4999928083301/5000000000000) (536343864041/100000000000000) (67042983009/12500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(703/262144) = (703/131072) by norm_num] at h3
  have h4 := trig_dbl (703/131072) (49999280832893/50000000000000) (4999928083301/5000000000000) (536343864041/100000000000000) (67042983009/12500000000000) (4999856167613/5000000000000) (99997123352729/100000000000000) (2499856167613/2500000000000) (49997123352729/50000000000000) (1072672299247/100000000000000) (67042018707/6250000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(703/131072) = (703/65536) by norm_num] at h4
  have h5 := trig_dbl (703/65536) (2499856167613/2500000000000) (49997123352729/50000000000000) (1072672299247/100000000000000) (67042018707/6250000000000) (24997123435011/25000000000000) (624928085887/625000000000) (12497123435011/12500000000000) (312428085887/312500000000) (26815264631/1250000000000) (2145221170631/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(703/65536) = (703/32768) by norm_num] at h5
  have h6 := trig_dbl (703/32768) (12497123435011/12500000000000) (312428085887/312500000000) (26815264631/1250000000000) (2145221170631/100000000000000) (1561780941499/1562500000000) (1249424753293/1250000000000) (780530941499/781250000000) (624424753293/625000000000) (4289455002061/100000000000000) (171578200101/4000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(703/32768) = (703/16384) by norm_num] at h6
  have h7 := trig_dbl (703/16384) (780530941499/781250000000) (624424753293/625000000000) (4289455002061/100000000000000) (171578200101/4000000000000) (99816005736417/100000000000000) (99816005766407/100000000000000) (49816005736417/50000000000000) (49816005766407/50000000000000) (8571014019267/100000000000000) (4285507010741/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(703/16384) = (703/8192) by norm_num] at h7
  have h8 := trig_dbl (703/8192) (49816005736417/50000000000000) (49816005766407/50000000000000) (8571014019267/100000000000000) (4285507010741/50000000000000) (99265377101229/100000000000000) (24816344305187/25000000000000) (49265377101229/50000000000000) (12316344305187/12500000000000) (4269736835507/25000000000000) (683157894269/4000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(703/8192) = (703/4096) by norm_num] at h8
  have h9 := trig_dbl (703/4096) (49265377101229/50000000000000) (12316344305187/12500000000000) (4269736835507/25000000000000) (683157894269/4000000000000) (97083095237051/100000000000000) (12135386963513/12500000000000) (47083095237051/50000000000000) (5885386963513/6250000000000) (33656031251881/100000000000000) (6731206272499/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(703/4096) = (703/2048) by norm_num] at h9
  have h10 := trig_dbl (703/2048) (47083095237051/50000000000000) (5885386963513/6250000000000) (33656031251881/100000000000000) (6731206272499/20000000000000) (5542044642753/6250000000000) (4433635802917/5000000000000) (2417044642753/3125000000000) (1933635802917/2500000000000) (63385204989339/100000000000000) (63385205831813/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(703/2048) = (703/1024) by norm_num] at h10
  exact h10

theorem cs10_0_8 : ((20541979682139/25000000000000) ≤ Real.cos (621/1024) ∧ Real.cos (621/1024) ≤ (8216792135659/10000000000000)) ∧ ((7124378146613/12500000000000) ≤ Real.sin (621/1024) ∧ Real.sin (621/1024) ≤ (2849751286027/5000000000000)) := by
  have h0 := trig_base (621/1048576) (99999982463077/100000000000000) (99999982463079/100000000000000) (29611585793/50000000000000) (14805792897/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (621/1048576) (99999982463077/100000000000000) (99999982463079/100000000000000) (29611585793/50000000000000) (14805792897/25000000000000) (99999964926157/100000000000000) (49999982463081/50000000000000) (49999964926157/50000000000000) (24999982463081/25000000000000) (148057903/125000000000) (23689264481/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/1048576) = (621/524288) by norm_num] at h1
  have h2 := trig_dbl (621/524288) (49999964926157/50000000000000) (24999982463081/25000000000000) (148057903/125000000000) (23689264481/20000000000000) (99999859704677/100000000000000) (49999929852349/50000000000000) (49999859704677/50000000000000) (24999929852349/25000000000000) (1895139829/800000000000) (59223119659/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/524288) = (621/262144) by norm_num] at h2
  have h3 := trig_dbl (621/262144) (49999859704677/50000000000000) (24999929852349/25000000000000) (1895139829/800000000000) (59223119659/25000000000000) (19999887763899/20000000000000) (4999971940979/5000000000000) (9999887763899/10000000000000) (2499971940979/2500000000000) (473783627853/100000000000000) (118445906969/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/262144) = (621/131072) by norm_num] at h3
  have h4 := trig_dbl (621/131072) (9999887763899/10000000000000) (2499971940979/2500000000000) (473783627853/100000000000000) (118445906969/25000000000000) (6249859705661/6250000000000) (99997755290917/100000000000000) (3124859705661/3125000000000) (49997755290917/50000000000000) (47377831029/5000000000000) (947556620629/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/131072) = (621/65536) by norm_num] at h4
  have h5 := trig_dbl (621/65536) (3124859705661/3125000000000) (49997755290917/50000000000000) (47377831029/5000000000000) (947556620629/100000000000000) (24997755340963/25000000000000) (99991021365217/100000000000000) (12497755340963/12500000000000) (49991021365217/50000000000000) (473757040397/25000000000000) (18950281617/1000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/65536) = (621/32768) by norm_num] at h5
  have h6 := trig_dbl (621/32768) (12497755340963/12500000000000) (49991021365217/50000000000000) (473757040397/25000000000000) (18950281617/1000000000000) (24991022170011/25000000000000) (1561938885711/1562500000000) (12491022170011/12500000000000) (780688885711/781250000000) (3789375732441/100000000000000) (378937573277/10000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/32768) = (621/16384) by norm_num] at h6
  have h7 := trig_dbl (621/16384) (12491022170011/12500000000000) (780688885711/781250000000) (3789375732441/100000000000000) (378937573277/10000000000000) (24964101576273/25000000000000) (99856406326917/100000000000000) (12464101576273/12500000000000) (49856406326917/50000000000000) (7573308205507/100000000000000) (7573308206993/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/16384) = (621/8192) by norm_num] at h7
  have h8 := trig_dbl (621/8192) (12464101576273/12500000000000) (49856406326917/50000000000000) (7573308205507/100000000000000) (7573308206993/100000000000000) (3107076562073/3125000000000) (49713225036693/50000000000000) (1544576562073/1562500000000) (24713225036693/25000000000000) (15103117238697/100000000000000) (15103117248273/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/8192) = (621/4096) by norm_num] at h8
  have h9 := trig_dbl (621/4096) (1544576562073/1562500000000) (24713225036693/25000000000000) (15103117238697/100000000000000) (15103117248273/100000000000000) (9771895833007/10000000000000) (97718958674277/100000000000000) (4771895833007/5000000000000) (47718958674277/50000000000000) (29859738753449/100000000000000) (29859738824971/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/4096) = (621/2048) by norm_num] at h9
  have h10 := trig_dbl (621/2048) (4771895833007/5000000000000) (47718958674277/50000000000000) (29859738753449/100000000000000) (29859738824971/100000000000000) (45541979682139/50000000000000) (18216792135659/20000000000000) (20541979682139/25000000000000) (8216792135659/10000000000000) (7124378146613/12500000000000) (2849751286027/5000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/2048) = (621/1024) by norm_num] at h10
  exact h10

theorem cs10_0_9 : ((286275762151/500000000000) ≤ Real.cos (3937/4096) ∧ Real.cos (3937/4096) ≤ (28627580534349/50000000000000)) ∧ ((40993433311291/50000000000000) ≤ Real.sin (3937/4096) ∧ Real.sin (3937/4096) ≤ (81986869585943/100000000000000)) := by
  have h0 := trig_base (3937/4194304) (49999977973217/50000000000000) (99999955946443/100000000000000) (23466345201/25000000000000) (93865380813/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (3937/4194304) (49999977973217/50000000000000) (99999955946443/100000000000000) (23466345201/25000000000000) (93865380813/100000000000000) (99999911892887/100000000000000) (49999955946453/50000000000000) (49999911892887/50000000000000) (24999955946453/25000000000000) (37546135781/20000000000000) (46932669731/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3937/4194304) = (3937/2097152) by norm_num] at h1
  have h2 := trig_dbl (3937/2097152) (49999911892887/50000000000000) (24999955946453/25000000000000) (37546135781/20000000000000) (46932669731/25000000000000) (49999823785929/50000000000000) (19999929514387/20000000000000) (24999823785929/25000000000000) (9999929514387/10000000000000) (375460696193/100000000000000) (46932587029/12500000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3937/2097152) = (3937/1048576) by norm_num] at h2
  have h3 := trig_dbl (3937/1048576) (24999823785929/25000000000000) (9999929514387/10000000000000) (375460696193/100000000000000) (46932587029/12500000000000) (249996475731/250000000000) (99998590292709/100000000000000) (124996475731/125000000000) (49998590292709/50000000000000) (750916099469/100000000000000) (750916099549/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3937/1048576) = (3937/524288) by norm_num] at h3
  have h4 := trig_dbl (3937/524288) (124996475731/125000000000) (49998590292709/50000000000000) (750916099469/100000000000000) (750916099549/100000000000000) (99994361249091/100000000000000) (99994361250327/100000000000000) (49994361249091/50000000000000) (49994361250327/50000000000000) (375447464013/25000000000000) (750894928111/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3937/524288) = (3937/262144) by norm_num] at h4
  have h5 := trig_dbl (3937/262144) (49994361249091/50000000000000) (49994361250327/50000000000000) (375447464013/25000000000000) (750894928111/50000000000000) (12497180783523/12500000000000) (12497180784141/12500000000000) (6247180783523/6250000000000) (6247180784141/6250000000000) (3003240983347/100000000000000) (1501620491881/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3937/262144) = (3937/131072) by norm_num] at h5
  have h6 := trig_dbl (3937/131072) (6247180783523/6250000000000) (6247180784141/6250000000000) (3003240983347/100000000000000) (1501620491881/50000000000000) (6244362838723/6250000000000) (12488725679917/12500000000000) (3119362838723/3125000000000) (6238725679917/6250000000000) (240150903801/4000000000000) (6003772596449/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3937/131072) = (3937/65536) by norm_num] at h6
  have h7 := trig_dbl (3937/65536) (3119362838723/3125000000000) (6238725679917/6250000000000) (240150903801/4000000000000) (6003772596449/100000000000000) (19927909416153/20000000000000) (19927909431939/20000000000000) (9927909416153/10000000000000) (9927909431939/10000000000000) (11985884880041/100000000000000) (749117805477/6250000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3937/65536) = (3937/32768) by norm_num] at h7
  have h8 := trig_dbl (3937/32768) (9927909416153/10000000000000) (9927909431939/10000000000000) (11985884880041/100000000000000) (749117805477/6250000000000) (98563385375339/100000000000000) (6160211605549/6250000000000) (48563385375339/50000000000000) (3035211605549/3125000000000) (2974869484037/12500000000000) (5949738981303/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3937/32768) = (3937/16384) by norm_num] at h8
  have h9 := trig_dbl (3937/16384) (48563385375339/50000000000000) (3035211605549/3125000000000) (2974869484037/12500000000000) (5949738981303/25000000000000) (94336095964547/100000000000000) (2948003036947/3125000000000) (44336095964547/50000000000000) (1385503036947/1562500000000) (46230314622279/100000000000000) (23115157511729/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3937/16384) = (3937/8192) by norm_num] at h9
  have h10 := trig_dbl (3937/8192) (44336095964547/50000000000000) (1385503036947/1562500000000) (46230314622279/100000000000000) (23115157511729/50000000000000) (786275762151/1000000000000) (78627580534349/100000000000000) (286275762151/500000000000) (28627580534349/50000000000000) (40993433311291/50000000000000) (81986869585943/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3937/8192) = (3937/4096) by norm_num] at h10
  exact h10

theorem cs10_0_10 : ((1356141796977/1562500000000) ≤ Real.cos (2129/4096) ∧ Real.cos (2129/4096) ≤ (43396538338421/50000000000000)) ∧ ((49668520291463/100000000000000) ≤ Real.sin (2129/4096) ∧ Real.sin (2129/4096) ≤ (49668520589129/100000000000000)) := by
  have h0 := trig_base (2129/4194304) (99999987117459/100000000000000) (4999999355873/5000000000000) (5075931331/10000000000000) (1586228541/3125000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2129/4194304) (99999987117459/100000000000000) (4999999355873/5000000000000) (5075931331/10000000000000) (1586228541/3125000000000) (99999974234919/100000000000000) (49999987117461/50000000000000) (49999974234919/50000000000000) (24999987117461/25000000000000) (101518613541/100000000000000) (50759306773/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/4194304) = (2129/2097152) by norm_num] at h1
  have h2 := trig_dbl (2129/2097152) (49999974234919/50000000000000) (24999987117461/25000000000000) (101518613541/100000000000000) (50759306773/50000000000000) (49999948469851/50000000000000) (19999979387943/20000000000000) (24999948469851/25000000000000) (9999979387943/10000000000000) (25379640307/12500000000000) (203037122467/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/2097152) = (2129/1048576) by norm_num] at h2
  have h3 := trig_dbl (2129/1048576) (24999948469851/25000000000000) (9999979387943/10000000000000) (25379640307/12500000000000) (203037122467/100000000000000) (781246779369/781250000000) (19999917551857/20000000000000) (390621779369/390625000000) (9999917551857/10000000000000) (406073407909/100000000000000) (101518351983/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/1048576) = (2129/524288) by norm_num] at h3
  have h4 := trig_dbl (2129/524288) (390621779369/390625000000) (9999917551857/10000000000000) (406073407909/100000000000000) (101518351983/25000000000000) (3999934041749/4000000000000) (49999175521969/50000000000000) (1999934041749/2000000000000) (24999175521969/25000000000000) (812140119817/100000000000000) (162428023973/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/524288) = (2129/262144) by norm_num] at h4
  have h5 := trig_dbl (2129/262144) (1999934041749/2000000000000) (24999175521969/25000000000000) (812140119817/100000000000000) (162428023973/20000000000000) (49996702141831/50000000000000) (19998680856903/20000000000000) (24996702141831/25000000000000) (9998680856903/10000000000000) (406056668073/25000000000000) (406056668099/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/262144) = (2129/131072) by norm_num] at h5
  have h6 := trig_dbl (2129/131072) (24996702141831/25000000000000) (9998680856903/10000000000000) (406056668073/25000000000000) (406056668099/25000000000000) (49986809437393/50000000000000) (99973618878199/100000000000000) (24986809437393/25000000000000) (49973618878199/50000000000000) (406003103381/12500000000000) (203001551707/6250000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/131072) = (2129/65536) by norm_num] at h6
  have h7 := trig_dbl (2129/65536) (24986809437393/25000000000000) (49973618878199/50000000000000) (406003103381/12500000000000) (203001551707/6250000000000) (49947251668847/50000000000000) (4994725167567/5000000000000) (24947251668847/25000000000000) (2494725167567/2500000000000) (6492622192109/100000000000000) (6492622193081/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/65536) = (2129/32768) by norm_num] at h7
  have h8 := trig_dbl (2129/32768) (24947251668847/25000000000000) (2494725167567/2500000000000) (6492622192109/100000000000000) (6492622193081/100000000000000) (49789229266303/50000000000000) (24894614646769/25000000000000) (24789229266303/25000000000000) (12394614646769/12500000000000) (6478923192691/50000000000000) (12957846390867/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/32768) = (2129/16384) by norm_num] at h8
  have h9 := trig_dbl (2129/16384) (24789229266303/25000000000000) (12394614646769/12500000000000) (6478923192691/50000000000000) (12957846390867/100000000000000) (98320942018773/100000000000000) (98320942234817/100000000000000) (48320942018773/50000000000000) (48320942234817/50000000000000) (25697201987581/100000000000000) (6424300506673/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/16384) = (2129/8192) by norm_num] at h9
  have h10 := trig_dbl (2129/8192) (48320942018773/50000000000000) (48320942234817/50000000000000) (25697201987581/100000000000000) (6424300506673/25000000000000) (2918641796977/3125000000000) (93396538338421/100000000000000) (1356141796977/1562500000000) (43396538338421/50000000000000) (49668520291463/100000000000000) (49668520589129/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/8192) = (2129/4096) by norm_num] at h10
  exact h10

theorem cs10_0_11 : ((3396548817287/5000000000000) ≤ Real.cos (3375/4096) ∧ Real.cos (3375/4096) ≤ (33965490819161/50000000000000)) ∧ ((14677031952833/20000000000000) ≤ Real.sin (3375/4096) ∧ Real.sin (3375/4096) ≤ (73385161293507/100000000000000)) := by
  have h0 := trig_base (3375/4194304) (49999983812947/50000000000000) (99999967625899/100000000000000) (80466261761/100000000000000) (40233130883/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (3375/4194304) (49999983812947/50000000000000) (99999967625899/100000000000000) (80466261761/100000000000000) (40233130883/50000000000000) (49999967625899/50000000000000) (99999935251809/100000000000000) (24999967625899/25000000000000) (49999935251809/50000000000000) (160932471421/100000000000000) (20116558929/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/4194304) = (3375/2097152) by norm_num] at h1
  have h2 := trig_dbl (3375/2097152) (24999967625899/25000000000000) (49999935251809/50000000000000) (160932471421/100000000000000) (20116558929/12500000000000) (99999741007359/100000000000000) (24999935251851/25000000000000) (49999741007359/50000000000000) (12499935251851/12500000000000) (160932263019/50000000000000) (321864526061/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/2097152) = (3375/1048576) by norm_num] at h2
  have h3 := trig_dbl (3375/1048576) (49999741007359/50000000000000) (12499935251851/12500000000000) (160932263019/50000000000000) (321864526061/100000000000000) (99998964032119/100000000000000) (999989640323/1000000000000) (49998964032119/50000000000000) (499989640323/500000000000) (321862858827/50000000000000) (643725717701/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/1048576) = (3375/524288) by norm_num] at h3
  have h4 := trig_dbl (3375/524288) (49998964032119/50000000000000) (499989640323/500000000000) (321862858827/50000000000000) (643725717701/100000000000000) (19999171234281/20000000000000) (9999585617213/10000000000000) (9999171234281/10000000000000) (4999585617213/5000000000000) (1287424760141/100000000000000) (16092809503/1250000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/524288) = (3375/262144) by norm_num] at h4
  have h5 := trig_dbl (3375/262144) (9999171234281/10000000000000) (4999585617213/5000000000000) (1287424760141/100000000000000) (16092809503/1250000000000) (12497928171559/12500000000000) (99983425375373/100000000000000) (6247928171559/6250000000000) (49983425375373/50000000000000) (128731806279/5000000000000) (321829515727/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/262144) = (3375/131072) by norm_num] at h5
  have h6 := trig_dbl (3375/131072) (6247928171559/6250000000000) (49983425375373/50000000000000) (128731806279/5000000000000) (321829515727/12500000000000) (99933712478619/100000000000000) (4996685624511/5000000000000) (49933712478619/50000000000000) (2496685624511/2500000000000) (5147565305767/100000000000000) (5147565306539/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/131072) = (3375/65536) by norm_num] at h6
  have h7 := trig_dbl (3375/65536) (49933712478619/50000000000000) (2496685624511/2500000000000) (5147565305767/100000000000000) (5147565306539/100000000000000) (19947005135179/20000000000000) (99735025722239/100000000000000) (9947005135179/10000000000000) (49735025722239/50000000000000) (10281481837723/100000000000000) (5140740920827/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/65536) = (3375/32768) by norm_num] at h7
  have h8 := trig_dbl (3375/32768) (9947005135179/10000000000000) (49735025722239/50000000000000) (10281481837723/100000000000000) (5140740920827/50000000000000) (98942911159277/100000000000000) (98942911343671/100000000000000) (48942911159277/50000000000000) (48942911343671/50000000000000) (2556748815927/12500000000000) (2556748819287/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/32768) = (3375/16384) by norm_num] at h8
  have h9 := trig_dbl (3375/16384) (48942911159277/50000000000000) (48942911343671/50000000000000) (2556748815927/12500000000000) (2556748819287/12500000000000) (19163268421959/20000000000000) (47908171415889/50000000000000) (9163268421959/10000000000000) (22908171415889/25000000000000) (250269460309/625000000000) (9776150843/24414062500) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/16384) = (3375/8192) by norm_num] at h9
  have h10 := trig_dbl (3375/8192) (9163268421959/10000000000000) (22908171415889/25000000000000) (250269460309/625000000000) (9776150843/24414062500) (8396548817287/10000000000000) (83965490819161/100000000000000) (3396548817287/5000000000000) (33965490819161/50000000000000) (14677031952833/20000000000000) (73385161293507/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/8192) = (3375/4096) by norm_num] at h10
  exact h10

theorem cs10_0_12 : ((35553228820571/50000000000000) ≤ Real.cos (1597/2048) ∧ Real.cos (1597/2048) ≤ (35553231499611/50000000000000)) ∧ ((14062533133377/20000000000000) ≤ Real.sin (1597/2048) ∧ Real.sin (1597/2048) ≤ (70312667124213/100000000000000)) := by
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
  exact h10

theorem cs10_0_13 : ((8218200571499/25000000000000) ≤ Real.cos (2531/2048) ∧ Real.cos (2531/2048) ≤ (16436405416847/50000000000000)) ∧ ((11805307415287/12500000000000) ≤ Real.sin (2531/2048) ∧ Real.sin (2531/2048) ≤ (9444246326981/10000000000000)) := by
  have h0 := trig_base (2531/4194304) (99999981793163/100000000000000) (19999996358633/20000000000000) (60343738707/100000000000000) (6034373871/10000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2531/4194304) (99999981793163/100000000000000) (19999996358633/20000000000000) (60343738707/100000000000000) (6034373871/10000000000000) (99999963586329/100000000000000) (49999981793167/50000000000000) (49999963586329/50000000000000) (24999981793167/25000000000000) (1508593193/1250000000000) (120687455447/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/4194304) = (2531/2097152) by norm_num] at h1
  have h2 := trig_dbl (2531/2097152) (49999963586329/50000000000000) (24999981793167/25000000000000) (1508593193/1250000000000) (120687455447/100000000000000) (99999854345369/100000000000000) (9999985434539/10000000000000) (49999854345369/50000000000000) (4999985434539/5000000000000) (241374735093/100000000000000) (60343683777/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/2097152) = (2531/1048576) by norm_num] at h2
  have h3 := trig_dbl (2531/1048576) (49999854345369/50000000000000) (4999985434539/5000000000000) (241374735093/100000000000000) (60343683777/25000000000000) (24999854345581/25000000000000) (99999417382409/100000000000000) (12499854345581/12500000000000) (49999417382409/50000000000000) (120687015973/25000000000000) (482748063923/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/1048576) = (2531/524288) by norm_num] at h3
  have h4 := trig_dbl (2531/524288) (12499854345581/12500000000000) (49999417382409/50000000000000) (120687015973/25000000000000) (482748063923/100000000000000) (99997669542873/100000000000000) (49998834771607/50000000000000) (49997669542873/50000000000000) (24998834771607/25000000000000) (965484877481/100000000000000) (482742438773/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/524288) = (2531/262144) by norm_num] at h4
  have h5 := trig_dbl (2531/262144) (49997669542873/50000000000000) (24998834771607/25000000000000) (965484877481/100000000000000) (482742438773/50000000000000) (99990678388733/100000000000000) (49995339195049/50000000000000) (49990678388733/50000000000000) (24995339195049/25000000000000) (1930879754117/100000000000000) (1930879754261/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/262144) = (2531/131072) by norm_num] at h5
  have h6 := trig_dbl (2531/131072) (49990678388733/50000000000000) (24995339195049/25000000000000) (1930879754117/100000000000000) (1930879754261/100000000000000) (99962717030629/100000000000000) (99962717036089/100000000000000) (49962717030629/50000000000000) (49962717036089/50000000000000) (772207910363/20000000000000) (3861039552209/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/131072) = (2531/65536) by norm_num] at h6
  have h7 := trig_dbl (2531/65536) (49962717030629/50000000000000) (49962717036089/50000000000000) (772207910363/20000000000000) (3861039552209/100000000000000) (24962730930827/25000000000000) (24962730936283/25000000000000) (12462730930827/12500000000000) (12462730936283/12500000000000) (1543264212571/20000000000000) (7716321064487/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/65536) = (2531/32768) by norm_num] at h7
  have h8 := trig_dbl (2531/32768) (12462730930827/12500000000000) (12462730936283/12500000000000) (1543264212571/20000000000000) (7716321064487/100000000000000) (49702291921341/50000000000000) (99404583929719/100000000000000) (24702291921341/25000000000000) (49404583929719/50000000000000) (15386629309157/100000000000000) (3846657329787/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/32768) = (2531/16384) by norm_num] at h8
  have h9 := trig_dbl (2531/16384) (24702291921341/25000000000000) (49404583929719/50000000000000) (15386629309157/100000000000000) (3846657329787/25000000000000) (97632516186743/100000000000000) (48816258265373/50000000000000) (47632516186743/50000000000000) (23816258265373/25000000000000) (1520340035521/5000000000000) (30406800783733/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/16384) = (2531/8192) by norm_num] at h9
  have h10 := trig_dbl (2531/8192) (47632516186743/50000000000000) (23816258265373/25000000000000) (1520340035521/5000000000000) (30406800783733/100000000000000) (90754263931213/100000000000000) (11344283155259/12500000000000) (40754263931213/50000000000000) (5094283155259/6250000000000) (11586819416209/20000000000000) (57934097639131/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/8192) = (2531/4096) by norm_num] at h10
  have h11 := trig_dbl (2531/4096) (40754263931213/50000000000000) (5094283155259/6250000000000) (11586819416209/20000000000000) (57934097639131/100000000000000) (33218200571499/50000000000000) (66436405416847/100000000000000) (8218200571499/25000000000000) (16436405416847/50000000000000) (11805307415287/12500000000000) (9444246326981/10000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/4096) = (2531/2048) by norm_num] at h11
  exact h11

theorem cs10_0_14 : ((14478456383543/25000000000000) ≤ Real.cos (61/64) ∧ Real.cos (61/64) ≤ (14478458551373/25000000000000)) ∧ ((81522926443349/100000000000000) ≤ Real.sin (61/64) ∧ Real.sin (61/64) ≤ (81522929389723/100000000000000)) := by
  have h0 := trig_base (61/65536) (49999978340927/50000000000000) (99999956681863/100000000000000) (93078599837/100000000000000) (46539299923/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (61/65536) (49999978340927/50000000000000) (99999956681863/100000000000000) (93078599837/100000000000000) (46539299923/50000000000000) (49999956681863/50000000000000) (19999982672749/20000000000000) (24999956681863/25000000000000) (9999982672749/10000000000000) (93078559517/50000000000000) (186157119053/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/65536) = (61/32768) by norm_num] at h1
  have h2 := trig_dbl (61/32768) (24999956681863/25000000000000) (9999982672749/10000000000000) (93078559517/50000000000000) (186157119053/100000000000000) (24999913363801/25000000000000) (99999653455281/100000000000000) (12499913363801/12500000000000) (49999653455281/50000000000000) (372313592949/100000000000000) (93078398247/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/32768) = (61/16384) by norm_num] at h2
  have h3 := trig_dbl (61/16384) (12499913363801/12500000000000) (49999653455281/50000000000000) (372313592949/100000000000000) (93078398247/25000000000000) (99998613825619/100000000000000) (12499826728241/12500000000000) (49998613825619/50000000000000) (6249826728241/6250000000000) (186155506241/25000000000000) (186155506261/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/16384) = (61/8192) by norm_num] at h3
  have h4 := trig_dbl (61/8192) (49998613825619/50000000000000) (6249826728241/6250000000000) (186155506241/25000000000000) (186155506261/25000000000000) (19998891075867/20000000000000) (24998613845143/25000000000000) (9998891075867/10000000000000) (12498613845143/12500000000000) (1489202762889/100000000000000) (1489202763059/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/8192) = (61/4096) by norm_num] at h4
  have h5 := trig_dbl (61/4096) (9998891075867/10000000000000) (12498613845143/12500000000000) (1489202762889/100000000000000) (1489202763059/100000000000000) (24994455686763/25000000000000) (99977822752001/100000000000000) (12494455686763/12500000000000) (49977822752001/50000000000000) (2978075243201/100000000000000) (93064851363/3125000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/4096) = (61/2048) by norm_num] at h5
  have h6 := trig_dbl (61/2048) (12494455686763/12500000000000) (49977822752001/50000000000000) (2978075243201/100000000000000) (93064851363/3125000000000) (99911310661429/100000000000000) (49955655340609/50000000000000) (49911310661429/50000000000000) (24955655340609/25000000000000) (5953508665283/100000000000000) (5953508666703/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/2048) = (61/1024) by norm_num] at h6
  have h7 := trig_dbl (61/1024) (49911310661429/50000000000000) (24955655340609/25000000000000) (5953508665283/100000000000000) (5953508666703/100000000000000) (99645557277667/100000000000000) (99645557356683/100000000000000) (49645557277667/50000000000000) (49645557356683/50000000000000) (11885896820737/100000000000000) (5942948414143/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/1024) = (61/512) by norm_num] at h7
  have h8 := trig_dbl (61/512) (49645557277667/50000000000000) (49645557356683/50000000000000) (11885896820737/100000000000000) (5942948414143/50000000000000) (24646813574101/25000000000000) (98587254610229/100000000000000) (12146813574101/12500000000000) (48587254610229/50000000000000) (23603278856413/100000000000000) (5900819727243/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/512) = (61/256) by norm_num] at h8
  have h9 := trig_dbl (61/256) (12146813574101/12500000000000) (48587254610229/50000000000000) (23603278856413/100000000000000) (5900819727243/25000000000000) (94428851202537/100000000000000) (94428852422369/100000000000000) (44428851202537/50000000000000) (44428852422369/50000000000000) (22936370240509/50000000000000) (45872740879459/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/256) = (61/128) by norm_num] at h9
  have h10 := trig_dbl (61/128) (44428851202537/50000000000000) (44428852422369/50000000000000) (22936370240509/50000000000000) (45872740879459/100000000000000) (39478456383543/50000000000000) (39478458551373/50000000000000) (14478456383543/25000000000000) (14478458551373/25000000000000) (81522926443349/100000000000000) (81522929389723/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/128) = (61/64) by norm_num] at h10
  exact h10

theorem cs10_0_15 : ((3013082984589/50000000000000) ≤ Real.cos (6187/4096) ∧ Real.cos (6187/4096) ≤ (3013089452409/50000000000000)) ∧ ((99818255691387/100000000000000) ≤ Real.sin (6187/4096) ∧ Real.sin (6187/4096) ≤ (19963652696293/20000000000000)) := by
  have h0 := trig_base (6187/8388608) (19999994560231/20000000000000) (99999972801159/100000000000000) (18438695189/25000000000000) (1843869519/2500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (6187/8388608) (19999994560231/20000000000000) (99999972801159/100000000000000) (18438695189/25000000000000) (1843869519/2500000000000) (99999945602317/100000000000000) (49999972801163/50000000000000) (49999945602317/50000000000000) (24999972801163/25000000000000) (147509521391/100000000000000) (737547607/500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/8388608) = (6187/4194304) by norm_num] at h1
  have h2 := trig_dbl (6187/4194304) (49999945602317/50000000000000) (24999972801163/25000000000000) (147509521391/100000000000000) (737547607/500000000000) (49999891204693/50000000000000) (99999782409423/100000000000000) (24999891204693/25000000000000) (49999782409423/50000000000000) (147509360907/50000000000000) (147509360917/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/4194304) = (6187/2097152) by norm_num] at h2
  have h3 := trig_dbl (6187/2097152) (24999891204693/25000000000000) (49999782409423/50000000000000) (147509360907/50000000000000) (147509360917/50000000000000) (99999129639437/100000000000000) (49999564819793/50000000000000) (49999129639437/50000000000000) (24999564819793/25000000000000) (118006975179/20000000000000) (590034875937/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/2097152) = (6187/1048576) by norm_num] at h3
  have h4 := trig_dbl (6187/1048576) (49999129639437/50000000000000) (24999564819793/25000000000000) (118006975179/20000000000000) (590034875937/100000000000000) (99996518588049/100000000000000) (49998259294323/50000000000000) (49996518588049/50000000000000) (24998259294323/25000000000000) (590024605033/50000000000000) (236009842031/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/1048576) = (6187/524288) by norm_num] at h4
  have h5 := trig_dbl (6187/524288) (49996518588049/50000000000000) (24998259294323/25000000000000) (590024605033/50000000000000) (236009842031/20000000000000) (19997214967401/20000000000000) (49993037419697/50000000000000) (9997214967401/10000000000000) (24993037419697/25000000000000) (471986818127/20000000000000) (1179967045421/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/524288) = (6187/262144) by norm_num] at h5
  have h6 := trig_dbl (6187/262144) (9997214967401/10000000000000) (24993037419697/25000000000000) (471986818127/20000000000000) (1179967045421/50000000000000) (49972153552213/50000000000000) (4997215355699/5000000000000) (24972153552213/25000000000000) (2497215355699/2500000000000) (943710736519/20000000000000) (943710736647/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/262144) = (6187/131072) by norm_num] at h6
  have h7 := trig_dbl (6187/131072) (24972153552213/25000000000000) (2497215355699/2500000000000) (943710736519/20000000000000) (943710736647/20000000000000) (6236084530353/6250000000000) (99777352523823/100000000000000) (3111084530353/3125000000000) (49777352523823/50000000000000) (9426595768489/100000000000000) (2356648942893/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/131072) = (6187/65536) by norm_num] at h7
  have h8 := trig_dbl (6187/65536) (3111084530353/3125000000000) (49777352523823/50000000000000) (9426595768489/100000000000000) (2356648942893/25000000000000) (99111392819217/100000000000000) (49555696485619/50000000000000) (49111392819217/50000000000000) (24555696485619/25000000000000) (18769239212311/100000000000000) (3753847846569/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/65536) = (6187/32768) by norm_num] at h8
  have h9 := trig_dbl (6187/32768) (49111392819217/50000000000000) (24555696485619/25000000000000) (18769239212311/100000000000000) (3753847846569/20000000000000) (96477156185737/100000000000000) (19295431356603/20000000000000) (46477156185737/50000000000000) (9295431356603/10000000000000) (18435669597473/50000000000000) (18435669674709/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/32768) = (6187/16384) by norm_num] at h9
  have h10 := trig_dbl (6187/16384) (46477156185737/50000000000000) (9295431356603/10000000000000) (18435669597473/50000000000000) (18435669674709/50000000000000) (17281008376907/20000000000000) (86405044105319/100000000000000) (7281008376907/10000000000000) (36405044105319/50000000000000) (68546999621631/100000000000000) (68547000789707/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/16384) = (6187/8192) by norm_num] at h10
  have h11 := trig_dbl (6187/8192) (7281008376907/10000000000000) (36405044105319/50000000000000) (68546999621631/100000000000000) (68547000789707/100000000000000) (53013082984589/100000000000000) (53013089452409/100000000000000) (3013082984589/50000000000000) (3013089452409/50000000000000) (99818255691387/100000000000000) (19963652696293/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/8192) = (6187/4096) by norm_num] at h11
  exact h11

theorem cs10_0_16 : ((10746358356689/25000000000000) ≤ Real.cos (2307/2048) ∧ Real.cos (2307/2048) ≤ (2686590149513/6250000000000)) ∧ ((90289821584147/100000000000000) ≤ Real.sin (2307/2048) ∧ Real.sin (2307/2048) ≤ (45144912639797/50000000000000)) := by
  have h0 := trig_base (2307/4194304) (49999992436629/50000000000000) (4999999243663/5000000000000) (1718848857/3125000000000) (27501581713/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2307/4194304) (49999992436629/50000000000000) (4999999243663/5000000000000) (1718848857/3125000000000) (27501581713/50000000000000) (49999984873259/50000000000000) (99999969746523/100000000000000) (24999984873259/25000000000000) (49999969746523/50000000000000) (110006310207/100000000000000) (27501577553/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/4194304) = (2307/2097152) by norm_num] at h1
  have h2 := trig_dbl (2307/2097152) (24999984873259/25000000000000) (49999969746523/50000000000000) (110006310207/100000000000000) (27501577553/25000000000000) (24999969746527/25000000000000) (99999878986129/100000000000000) (12499969746527/12500000000000) (49999878986129/50000000000000) (220012487291/100000000000000) (110006243651/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/2097152) = (2307/1048576) by norm_num] at h2
  have h3 := trig_dbl (2307/1048576) (12499969746527/12500000000000) (49999878986129/50000000000000) (220012487291/100000000000000) (110006243651/50000000000000) (99999515945017/100000000000000) (49999757972551/50000000000000) (49999515945017/50000000000000) (24999757972551/25000000000000) (440023909599/100000000000000) (220011954811/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/1048576) = (2307/524288) by norm_num] at h3
  have h4 := trig_dbl (2307/524288) (49999515945017/50000000000000) (24999757972551/25000000000000) (440023909599/100000000000000) (220011954811/50000000000000) (156246974671/156250000000) (99998063789781/100000000000000) (78121974671/78125000000) (49998063789781/50000000000000) (880039299367/100000000000000) (176007859883/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/524288) = (2307/262144) by norm_num] at h4
  have h5 := trig_dbl (2307/262144) (78121974671/78125000000) (49998063789781/50000000000000) (880039299367/100000000000000) (176007859883/20000000000000) (24998063826929/25000000000000) (99992255309081/100000000000000) (12498063826929/12500000000000) (49992255309081/50000000000000) (880005220539/50000000000000) (1760010441187/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/262144) = (2307/131072) by norm_num] at h5
  have h6 := trig_dbl (2307/131072) (12498063826929/12500000000000) (49992255309081/50000000000000) (880005220539/50000000000000) (1760010441187/100000000000000) (49984511815037/50000000000000) (49984511817767/50000000000000) (24984511815037/25000000000000) (24984511817767/25000000000000) (439934456573/12500000000000) (3519475652899/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/131072) = (2307/65536) by norm_num] at h6
  have h7 := trig_dbl (2307/65536) (24984511815037/25000000000000) (24984511817767/25000000000000) (439934456573/12500000000000) (3519475652899/100000000000000) (19975226580343/20000000000000) (99876132923543/100000000000000) (9975226580343/10000000000000) (49876132923543/50000000000000) (7034590481977/100000000000000) (439661905211/6250000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/65536) = (2307/32768) by norm_num] at h7
  have h8 := trig_dbl (2307/32768) (9975226580343/10000000000000) (49876132923543/50000000000000) (7034590481977/100000000000000) (439661905211/6250000000000) (99505145329181/100000000000000) (49752572708139/50000000000000) (49505145329181/50000000000000) (24752572708139/25000000000000) (1754290848941/12500000000000) (14034326800463/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/32768) = (2307/16384) by norm_num] at h8
  have h9 := trig_dbl (2307/16384) (49505145329181/50000000000000) (24752572708139/25000000000000) (1754290848941/12500000000000) (14034326800463/100000000000000) (98030376562533/100000000000000) (49015188453737/50000000000000) (48030376562533/50000000000000) (24015188453737/25000000000000) (3473856937059/12500000000000) (1389542778153/5000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/16384) = (2307/8192) by norm_num] at h9
  have h10 := trig_dbl (2307/8192) (48030376562533/50000000000000) (24015188453737/25000000000000) (3473856937059/12500000000000) (1389542778153/5000000000000) (23069170727387/25000000000000) (92276684234961/100000000000000) (10569170727387/12500000000000) (42276684234961/50000000000000) (53392210179619/100000000000000) (26696105345499/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/8192) = (2307/4096) by norm_num] at h10
  have h11 := trig_dbl (2307/4096) (10569170727387/12500000000000) (42276684234961/50000000000000) (53392210179619/100000000000000) (26696105345499/50000000000000) (35746358356689/50000000000000) (8936590149513/12500000000000) (10746358356689/25000000000000) (2686590149513/6250000000000) (90289821584147/100000000000000) (45144912639797/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/4096) = (2307/2048) by norm_num] at h11
  exact h11

theorem cs10_0_17 : ((-5318054542183/25000000000000) ≤ Real.cos (457/256) ∧ Real.cos (457/256) ≤ (-2127220056969/10000000000000)) ∧ ((97711264621261/100000000000000) ≤ Real.sin (457/256) ∧ Real.sin (457/256) ≤ (9771127832017/10000000000000)) := by
  have h0 := trig_base (457/524288) (19999992402117/20000000000000) (3124998812831/3125000000000) (43582910739/50000000000000) (17433164297/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (457/524288) (19999992402117/20000000000000) (3124998812831/3125000000000) (43582910739/50000000000000) (17433164297/20000000000000) (1562498812831/1562500000000) (99999924021199/100000000000000) (781248812831/781250000000) (49999924021199/50000000000000) (21791447091/12500000000000) (174331576743/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(457/524288) = (457/262144) by norm_num] at h1
  have h2 := trig_dbl (457/262144) (781248812831/781250000000) (49999924021199/50000000000000) (21791447091/12500000000000) (174331576743/100000000000000) (49999848042483/50000000000000) (99999696085027/100000000000000) (24999848042483/25000000000000) (49999696085027/50000000000000) (69732524727/20000000000000) (174331311833/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(457/262144) = (457/131072) by norm_num] at h2
  have h3 := trig_dbl (457/131072) (24999848042483/25000000000000) (49999696085027/50000000000000) (69732524727/20000000000000) (174331311833/50000000000000) (49999392171779/50000000000000) (99998784343803/100000000000000) (24999392171779/25000000000000) (49998784343803/50000000000000) (697321008717/100000000000000) (697321008781/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(457/131072) = (457/65536) by norm_num] at h3
  have h4 := trig_dbl (457/65536) (24999392171779/25000000000000) (49998784343803/50000000000000) (697321008717/100000000000000) (697321008781/100000000000000) (390606005599/390625000000) (3999805497373/4000000000000) (195293505599/195312500000) (1999805497373/2000000000000) (697304054661/50000000000000) (697304054729/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(457/65536) = (457/32768) by norm_num] at h4
  have h5 := trig_dbl (457/32768) (195293505599/195312500000) (1999805497373/2000000000000) (697304054661/50000000000000) (697304054729/50000000000000) (49990275339579/50000000000000) (49990275341541/50000000000000) (24990275339579/25000000000000) (24990275341541/25000000000000) (43577265057/1562500000000) (348618120497/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(457/32768) = (457/16384) by norm_num] at h5
  have h6 := trig_dbl (457/16384) (24990275339579/25000000000000) (24990275341541/25000000000000) (43577265057/1562500000000) (348618120497/12500000000000) (3996888713907/4000000000000) (49961108931683/50000000000000) (1996888713907/2000000000000) (24961108931683/25000000000000) (5575720203879/100000000000000) (2787860102487/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(457/16384) = (457/8192) by norm_num] at h6
  have h7 := trig_dbl (457/8192) (1996888713907/2000000000000) (24961108931683/25000000000000) (5575720203879/100000000000000) (2787860102487/50000000000000) (24922278348307/25000000000000) (12461139181987/12500000000000) (12422278348307/12500000000000) (6211139181987/6250000000000) (11134092747029/100000000000000) (2783523188179/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(457/8192) = (457/4096) by norm_num] at h7
  have h8 := trig_dbl (457/4096) (12422278348307/12500000000000) (6211139181987/6250000000000) (11134092747029/100000000000000) (2783523188179/25000000000000) (49380159796101/50000000000000) (98760319841317/100000000000000) (24380159796101/25000000000000) (48760319841317/50000000000000) (22129727881513/100000000000000) (22129727920727/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(457/4096) = (457/2048) by norm_num] at h8
  have h9 := trig_dbl (457/2048) (24380159796101/25000000000000) (48760319841317/50000000000000) (22129727881513/100000000000000) (22129727920727/100000000000000) (95102750669347/100000000000000) (47551375820551/50000000000000) (45102750669347/50000000000000) (22551375820551/25000000000000) (43162104159641/100000000000000) (43162104456639/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(457/2048) = (457/1024) by norm_num] at h9
  have h10 := trig_dbl (457/1024) (45102750669347/50000000000000) (22551375820551/25000000000000) (43162104159641/100000000000000) (43162104456639/100000000000000) (81370324717651/100000000000000) (40685164111979/50000000000000) (31370324717651/50000000000000) (15685164111979/25000000000000) (38934592445533/50000000000000) (19467296776151/25000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(457/1024) = (457/512) by norm_num] at h10
  have h11 := trig_dbl (457/512) (31370324717651/50000000000000) (15685164111979/25000000000000) (38934592445533/50000000000000) (19467296776151/25000000000000) (19681945457817/50000000000000) (7872779943031/20000000000000) (-5318054542183/25000000000000) (-2127220056969/10000000000000) (97711264621261/100000000000000) (9771127832017/10000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(457/512) = (457/256) by norm_num] at h11
  exact h11

theorem cs10_0_18 : ((167451358399/625000000000) ≤ Real.cos (5323/4096) ∧ Real.cos (5323/4096) ≤ (13396114370387/50000000000000)) ∧ ((96344050573799/100000000000000) ≤ Real.sin (5323/4096) ∧ Real.sin (5323/4096) ≤ (96344056180317/100000000000000)) := by
  have h0 := trig_base (5323/8388608) (99999979867247/100000000000000) (399999919469/400000000000) (7931887571/12500000000000) (63455100571/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (5323/8388608) (99999979867247/100000000000000) (399999919469/400000000000) (7931887571/12500000000000) (63455100571/100000000000000) (49999979867249/50000000000000) (19999991946901/20000000000000) (24999979867249/25000000000000) (9999991946901/10000000000000) (25382035117/20000000000000) (15863771949/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/8388608) = (5323/4194304) by norm_num] at h1
  have h2 := trig_dbl (5323/4194304) (24999979867249/25000000000000) (9999991946901/10000000000000) (25382035117/20000000000000) (15863771949/12500000000000) (12499979867257/12500000000000) (19999967787617/20000000000000) (6249979867257/6250000000000) (9999967787617/10000000000000) (50764029353/20000000000000) (12691007339/5000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/4194304) = (5323/2097152) by norm_num] at h2
  have h3 := trig_dbl (5323/2097152) (6249979867257/6250000000000) (9999967787617/10000000000000) (50764029353/20000000000000) (12691007339/5000000000000) (99999355753261/100000000000000) (49999677876689/50000000000000) (49999355753261/50000000000000) (24999677876689/25000000000000) (507638658299/100000000000000) (50763865833/10000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/2097152) = (5323/1048576) by norm_num] at h3
  have h4 := trig_dbl (5323/1048576) (49999355753261/50000000000000) (24999677876689/25000000000000) (507638658299/100000000000000) (50763865833/10000000000000) (49998711514823/50000000000000) (19999484606023/20000000000000) (24998711514823/25000000000000) (9999484606023/10000000000000) (203052846963/20000000000000) (1015264234881/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/1048576) = (5323/524288) by norm_num] at h4
  have h5 := trig_dbl (5323/524288) (24998711514823/25000000000000) (9999484606023/10000000000000) (203052846963/20000000000000) (1015264234881/100000000000000) (19997938476843/20000000000000) (99989692386091/100000000000000) (9997938476843/10000000000000) (49989692386091/50000000000000) (507605954349/25000000000000) (507605954387/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/524288) = (5323/262144) by norm_num] at h5
  have h6 := trig_dbl (5323/262144) (9997938476843/10000000000000) (49989692386091/50000000000000) (507605954349/25000000000000) (507605954387/25000000000000) (99958773786737/100000000000000) (99958773794241/100000000000000) (49958773786737/50000000000000) (49958773794241/50000000000000) (253750655103/6250000000000) (812002096421/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/262144) = (5323/131072) by norm_num] at h6
  have h7 := trig_dbl (5323/131072) (49958773786737/50000000000000) (49958773794241/50000000000000) (253750655103/6250000000000) (812002096421/20000000000000) (49917581565487/50000000000000) (49917581580483/50000000000000) (24917581565487/25000000000000) (24917581580483/25000000000000) (8113325808977/100000000000000) (811332581111/10000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/131072) = (5323/65536) by norm_num] at h7
  have h8 := trig_dbl (5323/65536) (24917581565487/25000000000000) (24917581580483/25000000000000) (8113325808977/100000000000000) (811332581111/10000000000000) (99341739371631/100000000000000) (19868347898241/20000000000000) (49341739371631/50000000000000) (9868347898241/10000000000000) (4043289152251/25000000000000) (1617315662299/10000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/65536) = (5323/32768) by norm_num] at h8
  have h9 := trig_dbl (5323/32768) (49341739371631/50000000000000) (9868347898241/10000000000000) (4043289152251/25000000000000) (1617315662299/10000000000000) (48692144884359/50000000000000) (48692145120359/50000000000000) (23692144884359/25000000000000) (23692145120359/25000000000000) (31920467128721/100000000000000) (15960233616841/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/32768) = (5323/16384) by norm_num] at h9
  have h10 := trig_dbl (5323/16384) (23692144884359/25000000000000) (23692145120359/25000000000000) (31920467128721/100000000000000) (15960233616841/50000000000000) (89810836675433/100000000000000) (17962167692933/20000000000000) (39810836675433/50000000000000) (7962167692933/10000000000000) (30250573279603/50000000000000) (12100229472161/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/16384) = (5323/8192) by norm_num] at h10
  have h11 := trig_dbl (5323/8192) (39810836675433/50000000000000) (7962167692933/10000000000000) (30250573279603/50000000000000) (12100229472161/20000000000000) (792451358399/1250000000000) (63396114370387/100000000000000) (167451358399/625000000000) (13396114370387/50000000000000) (96344050573799/100000000000000) (96344056180317/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/8192) = (5323/4096) by norm_num] at h11
  exact h11

theorem cs10_0_19 : ((-23487970680939/50000000000000) ≤ Real.cos (8437/4096) ∧ Real.cos (8437/4096) ≤ (-2348796468789/5000000000000)) ∧ ((88279443518943/100000000000000) ≤ Real.sin (8437/4096) ∧ Real.sin (8437/4096) ≤ (44139727859739/50000000000000)) := by
  have h0 := trig_base (8437/16777216) (24999996838841/25000000000000) (19999997471073/20000000000000) (50288436677/100000000000000) (25144218339/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (8437/16777216) (24999996838841/25000000000000) (19999997471073/20000000000000) (50288436677/100000000000000) (25144218339/50000000000000) (99999974710729/100000000000000) (24999993677683/25000000000000) (49999974710729/50000000000000) (12499993677683/12500000000000) (25144215159/25000000000000) (100576860639/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8437/16777216) = (8437/8388608) by norm_num] at h1
  have h2 := trig_dbl (8437/8388608) (49999974710729/50000000000000) (12499993677683/12500000000000) (25144215159/25000000000000) (100576860639/100000000000000) (99999898842941/100000000000000) (49999949421477/50000000000000) (49999898842941/50000000000000) (24999949421477/25000000000000) (201153619531/100000000000000) (100576809769/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8437/8388608) = (8437/4194304) by norm_num] at h2
  have h3 := trig_dbl (8437/4194304) (49999898842941/50000000000000) (24999949421477/25000000000000) (201153619531/100000000000000) (100576809769/50000000000000) (99999595372173/100000000000000) (49999797686113/50000000000000) (49999595372173/50000000000000) (24999797686113/25000000000000) (402306425137/100000000000000) (6286037893/1562500000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8437/4194304) = (8437/2097152) by norm_num] at h3
  have h4 := trig_dbl (8437/2097152) (49999595372173/50000000000000) (24999797686113/25000000000000) (402306425137/100000000000000) (6286037893/1562500000000) (2499959537381/2500000000000) (99998381495453/100000000000000) (1249959537381/1250000000000) (49998381495453/50000000000000) (804606338899/100000000000000) (80460633893/10000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8437/2097152) = (8437/1048576) by norm_num] at h4
  have h5 := trig_dbl (8437/1048576) (1249959537381/1250000000000) (49998381495453/50000000000000) (804606338899/100000000000000) (80460633893/10000000000000) (49996763042871/50000000000000) (19998705217319/20000000000000) (24996763042871/25000000000000) (9998705217319/10000000000000) (160916058743/10000000000000) (128732847/8000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8437/1048576) = (8437/524288) by norm_num] at h5
  have h6 := trig_dbl (8437/524288) (24996763042871/25000000000000) (9998705217319/10000000000000) (160916058743/10000000000000) (128732847/8000000000) (9997410601943/10000000000000) (99974106022843/100000000000000) (4997410601943/5000000000000) (49974106022843/50000000000000) (3217904472153/100000000000000) (3217904472349/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8437/524288) = (8437/262144) by norm_num] at h6
  have h7 := trig_dbl (8437/262144) (4997410601943/5000000000000) (49974106022843/50000000000000) (3217904472153/100000000000000) (3217904472349/100000000000000) (99896450897649/100000000000000) (19979290182259/20000000000000) (49896450897649/50000000000000) (9979290182259/10000000000000) (643247597007/10000000000000) (3216237985451/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8437/262144) = (8437/131072) by norm_num] at h7
  have h8 := trig_dbl (8437/131072) (49896450897649/50000000000000) (9979290182259/10000000000000) (643247597007/10000000000000) (3216237985451/50000000000000) (99586232487259/100000000000000) (99586232541731/100000000000000) (49586232487259/50000000000000) (49586232541731/50000000000000) (3209577213909/25000000000000) (1604788607601/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8437/131072) = (8437/65536) by norm_num] at h8
  have h9 := trig_dbl (8437/65536) (49586232487259/50000000000000) (49586232541731/50000000000000) (3209577213909/25000000000000) (1604788607601/12500000000000) (98351778091219/100000000000000) (19670355661461/20000000000000) (48351778091219/50000000000000) (9670355661461/10000000000000) (1591508419147/6250000000000) (3183016843073/12500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8437/65536) = (8437/32768) by norm_num] at h9
  have h10 := trig_dbl (8437/32768) (48351778091219/50000000000000) (9670355661461/10000000000000) (1591508419147/6250000000000) (3183016843073/12500000000000) (93515777783299/100000000000000) (93515778619151/100000000000000) (43515777783299/50000000000000) (43515778619151/50000000000000) (49249447624257/100000000000000) (49249447918299/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8437/32768) = (8437/16384) by norm_num] at h10
  have h11 := trig_dbl (8437/16384) (43515777783299/50000000000000) (43515778619151/50000000000000) (49249447624257/100000000000000) (49249447918299/100000000000000) (37872458321709/50000000000000) (75744919553239/100000000000000) (12872458321709/25000000000000) (25744919553239/50000000000000) (17145024150139/20000000000000) (685800983273/800000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8437/16384) = (8437/8192) by norm_num] at h11
  have h12 := trig_dbl (8437/8192) (12872458321709/25000000000000) (25744919553239/50000000000000) (17145024150139/20000000000000) (685800983273/800000000000) (26512029319061/100000000000000) (2651203531211/10000000000000) (-23487970680939/50000000000000) (-2348796468789/5000000000000) (88279443518943/100000000000000) (44139727859739/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8437/8192) = (8437/4096) by norm_num] at h12
  exact h12

theorem cs10_0_20 : ((3237659612521/5000000000000) ≤ Real.cos (3549/4096) ∧ Real.cos (3549/4096) ≤ (1618829959981/2500000000000)) ∧ ((76203826320409/100000000000000) ≤ Real.sin (3549/4096) ∧ Real.sin (3549/4096) ≤ (76203828198377/100000000000000)) := by
  have h0 := trig_base (3549/4194304) (49999982100857/50000000000000) (2499999105043/2500000000000) (84614743623/100000000000000) (84614743629/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (3549/4194304) (49999982100857/50000000000000) (2499999105043/2500000000000) (84614743623/100000000000000) (84614743629/100000000000000) (1249999105043/1250000000000) (99999928403453/100000000000000) (624999105043/625000000000) (49999928403453/50000000000000) (21153678333/12500000000000) (169229426677/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/4194304) = (3549/2097152) by norm_num] at h1
  have h2 := trig_dbl (3549/2097152) (624999105043/625000000000) (49999928403453/50000000000000) (21153678333/12500000000000) (169229426677/100000000000000) (19999942722793/20000000000000) (49999856807009/50000000000000) (9999942722793/10000000000000) (24999856807009/25000000000000) (169229184339/50000000000000) (67691673741/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/2097152) = (3549/1048576) by norm_num] at h2
  have h3 := trig_dbl (3549/1048576) (9999942722793/10000000000000) (24999856807009/25000000000000) (169229184339/50000000000000) (67691673741/20000000000000) (4999942722957/5000000000000) (99998854459353/100000000000000) (2499942722957/2500000000000) (49998854459353/50000000000000) (135382572033/20000000000000) (676912860221/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/1048576) = (3549/524288) by norm_num] at h3
  have h4 := trig_dbl (3549/524288) (2499942722957/2500000000000) (49998854459353/50000000000000) (135382572033/20000000000000) (676912860221/100000000000000) (1999908357781/2000000000000) (99995417889903/100000000000000) (999908357781/1000000000000) (49995417889903/50000000000000) (338448675769/25000000000000) (270758940639/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/524288) = (3549/262144) by norm_num] at h4
  have h5 := trig_dbl (3549/262144) (999908357781/1000000000000) (49995417889903/50000000000000) (338448675769/25000000000000) (270758940639/20000000000000) (99981672396029/100000000000000) (49990836199721/50000000000000) (49981672396029/50000000000000) (24990836199721/25000000000000) (54146825533/2000000000000) (541468255387/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/262144) = (3549/131072) by norm_num] at h5
  have h6 := trig_dbl (3549/131072) (49981672396029/50000000000000) (24990836199721/25000000000000) (54146825533/2000000000000) (541468255387/20000000000000) (49963351510079/50000000000000) (49963351516903/50000000000000) (24963351510079/25000000000000) (24963351516903/25000000000000) (108253955803/2000000000000) (5412697791091/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/131072) = (3549/65536) by norm_num] at h6
  have h7 := trig_dbl (3549/65536) (24963351510079/25000000000000) (24963351516903/25000000000000) (108253955803/2000000000000) (5412697791091/100000000000000) (49853513489261/50000000000000) (19941405406607/20000000000000) (24853513489261/25000000000000) (9941405406607/10000000000000) (10809526204267/100000000000000) (5404763104551/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/65536) = (3549/32768) by norm_num] at h7
  have h8 := trig_dbl (3549/32768) (24853513489261/25000000000000) (9941405406607/10000000000000) (10809526204267/100000000000000) (5404763104551/50000000000000) (4941577062087/5000000000000) (19766308291703/20000000000000) (2441577062087/2500000000000) (9766308291703/10000000000000) (21492376426421/100000000000000) (10746188229803/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/32768) = (3549/16384) by norm_num] at h8
  have h9 := trig_dbl (3549/16384) (2441577062087/2500000000000) (9766308291703/10000000000000) (21492376426421/100000000000000) (10746188229803/50000000000000) (381523107207/400000000000) (95380777648587/100000000000000) (181523107207/200000000000) (45380777648587/50000000000000) (41980234633991/100000000000000) (41980234885171/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/16384) = (3549/8192) by norm_num] at h9
  have h10 := trig_dbl (3549/8192) (181523107207/200000000000) (45380777648587/50000000000000) (41980234633991/100000000000000) (41980234885171/100000000000000) (8237659612521/10000000000000) (4118829959981/5000000000000) (3237659612521/5000000000000) (1618829959981/2500000000000) (76203826320409/100000000000000) (76203828198377/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/8192) = (3549/4096) by norm_num] at h10
  exact h10

theorem cs10_0_21 : ((306599486157/1562500000000) ≤ Real.cos (5625/4096) ∧ Real.cos (5625/4096) ≤ (981118904767/5000000000000)) ∧ ((784447281611/800000000000) ≤ Real.sin (5625/4096) ∧ Real.sin (5625/4096) ≤ (12256989500757/12500000000000)) := by
  have h0 := trig_base (5625/8388608) (49999988758991/50000000000000) (19999995503597/20000000000000) (33527610173/50000000000000) (67055220349/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (5625/8388608) (49999988758991/50000000000000) (19999995503597/20000000000000) (33527610173/50000000000000) (67055220349/100000000000000) (99999955035969/100000000000000) (12499994379497/12500000000000) (49999955035969/50000000000000) (6249994379497/6250000000000) (134110410541/100000000000000) (33527602637/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5625/8388608) = (5625/4194304) by norm_num] at h1
  have h2 := trig_dbl (5625/4194304) (49999955035969/50000000000000) (6249994379497/6250000000000) (134110410541/100000000000000) (33527602637/25000000000000) (24999955035989/25000000000000) (19999964028797/20000000000000) (12499955035989/12500000000000) (9999964028797/10000000000000) (67055144969/25000000000000) (268220579891/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5625/4194304) = (5625/2097152) by norm_num] at h2
  have h3 := trig_dbl (5625/2097152) (12499955035989/12500000000000) (9999964028797/10000000000000) (67055144969/25000000000000) (268220579891/100000000000000) (99999280577117/100000000000000) (49999640288617/50000000000000) (49999280577117/50000000000000) (24999640288617/25000000000000) (134109807527/25000000000000) (536439230139/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5625/2097152) = (5625/1048576) by norm_num] at h3
  have h4 := trig_dbl (5625/1048576) (49999280577117/50000000000000) (24999640288617/25000000000000) (134109807527/25000000000000) (536439230139/100000000000000) (9999712232917/10000000000000) (99997122329639/100000000000000) (4999712232917/5000000000000) (49997122329639/50000000000000) (1072863023149/100000000000000) (214572604643/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5625/1048576) = (5625/524288) by norm_num] at h4
  have h5 := trig_dbl (5625/524288) (4999712232917/5000000000000) (49997122329639/50000000000000) (1072863023149/100000000000000) (214572604643/20000000000000) (99988489647919/100000000000000) (24997122412449/25000000000000) (49988489647919/50000000000000) (12497122412449/12500000000000) (134100159527/6250000000000) (1072801276293/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5625/524288) = (5625/262144) by norm_num] at h5
  have h6 := trig_dbl (5625/262144) (49988489647919/50000000000000) (12497122412449/12500000000000) (134100159527/6250000000000) (1072801276293/50000000000000) (24988490972801/25000000000000) (99953963898711/100000000000000) (12488490972801/12500000000000) (49953963898711/50000000000000) (4290217239231/100000000000000) (4290217239701/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5625/262144) = (5625/131072) by norm_num] at h6
  have h7 := trig_dbl (5625/131072) (12488490972801/12500000000000) (49953963898711/50000000000000) (4290217239231/100000000000000) (4290217239701/100000000000000) (24953985084437/25000000000000) (99815940367749/100000000000000) (12453985084437/12500000000000) (49815940367749/50000000000000) (4286267141079/50000000000000) (8572534284387/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5625/131072) = (5625/65536) by norm_num] at h7
  have h8 := trig_dbl (5625/65536) (12453985084437/12500000000000) (49815940367749/50000000000000) (4286267141079/50000000000000) (8572534284387/100000000000000) (49632558234681/50000000000000) (3970604663557/4000000000000) (24632558234681/25000000000000) (1970604663557/2000000000000) (17081954253731/100000000000000) (17081954268461/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5625/65536) = (5625/32768) by norm_num] at h8
  have h9 := trig_dbl (5625/32768) (24632558234681/25000000000000) (1970604663557/2000000000000) (17081954253731/100000000000000) (17081954268461/100000000000000) (12135258503699/12500000000000) (19416413700163/20000000000000) (5885258503699/6250000000000) (9416413700163/10000000000000) (16830889316687/50000000000000) (33661778744097/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5625/32768) = (5625/16384) by norm_num] at h9
  have h10 := trig_dbl (5625/16384) (5885258503699/6250000000000) (9416413700163/10000000000000) (16830889316687/50000000000000) (33661778744097/100000000000000) (3546753807909/4000000000000) (44334423486309/50000000000000) (1546753807909/2000000000000) (19334423486309/25000000000000) (63394646064543/100000000000000) (12678929381511/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5625/16384) = (5625/8192) by norm_num] at h10
  have h11 := trig_dbl (5625/8192) (1546753807909/2000000000000) (19334423486309/25000000000000) (63394646064543/100000000000000) (12678929381511/20000000000000) (1869099486157/3125000000000) (5981118904767/10000000000000) (306599486157/1562500000000) (981118904767/5000000000000) (784447281611/800000000000) (12256989500757/12500000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5625/8192) = (5625/4096) by norm_num] at h11
  exact h11

theorem cs10_0_22 : ((700626747273/2000000000000) ≤ Real.cos (621/512) ∧ Real.cos (621/512) ≤ (4378918250157/12500000000000)) ∧ ((93663251926783/100000000000000) ≤ Real.sin (621/512) ∧ Real.sin (621/512) ≤ (23415813955611/25000000000000)) := by
  have h := trig_dbl (621/1024) (20541979682139/25000000000000) (8216792135659/10000000000000) (7124378146613/12500000000000) (2849751286027/5000000000000) (2700626747273/4000000000000) (16878918250157/25000000000000) (700626747273/2000000000000) (4378918250157/12500000000000) (93663251926783/100000000000000) (23415813955611/25000000000000) cs10_0_8.1 cs10_0_8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/1024) = (621/512) by norm_num] at h
  exact h

theorem cs10_0_23 : ((-1722993476761/5000000000000) ≤ Real.cos (7875/4096) ∧ Real.cos (7875/4096) ≤ (-17229924867759/50000000000000)) ∧ ((46937500596137/50000000000000) ≤ Real.sin (7875/4096) ∧ Real.sin (7875/4096) ≤ (23468754692167/25000000000000)) := by
  have h0 := trig_base (7875/8388608) (24999988983811/25000000000000) (99999955935253/100000000000000) (2933665679/3125000000000) (93877301737/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (7875/8388608) (24999988983811/25000000000000) (99999955935253/100000000000000) (2933665679/3125000000000) (93877301737/100000000000000) (99999911870507/100000000000000) (49999955935263/50000000000000) (49999911870507/50000000000000) (24999955935263/25000000000000) (93877260361/50000000000000) (187754520741/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7875/8388608) = (7875/4194304) by norm_num] at h1
  have h2 := trig_dbl (7875/4194304) (49999911870507/50000000000000) (24999955935263/25000000000000) (93877260361/50000000000000) (187754520741/100000000000000) (49999823741169/50000000000000) (19999929496483/20000000000000) (24999823741169/25000000000000) (9999929496483/10000000000000) (15020335183/4000000000000) (187754189807/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7875/4194304) = (7875/2097152) by norm_num] at h2
  have h3 := trig_dbl (7875/2097152) (24999823741169/25000000000000) (9999929496483/10000000000000) (15020335183/4000000000000) (187754189807/50000000000000) (49999294967161/50000000000000) (99998589934631/100000000000000) (24999294967161/25000000000000) (49998589934631/50000000000000) (93876433027/12500000000000) (93876433037/12500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7875/2097152) = (7875/1048576) by norm_num] at h3
  have h4 := trig_dbl (7875/1048576) (24999294967161/25000000000000) (49998589934631/50000000000000) (93876433027/12500000000000) (93876433037/12500000000000) (99994359816819/100000000000000) (12499294977257/12500000000000) (49994359816819/50000000000000) (6249294977257/6250000000000) (375495142353/25000000000000) (750990284791/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7875/1048576) = (7875/524288) by norm_num] at h4
  have h5 := trig_dbl (7875/524288) (49994359816819/50000000000000) (6249294977257/6250000000000) (375495142353/25000000000000) (750990284791/50000000000000) (49988720269871/50000000000000) (99977440544691/100000000000000) (24988720269871/25000000000000) (49977440544691/50000000000000) (1501811140501/50000000000000) (3003622281417/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7875/524288) = (7875/262144) by norm_num] at h5
  have h6 := trig_dbl (7875/262144) (24988720269871/25000000000000) (49977440544691/50000000000000) (1501811140501/50000000000000) (3003622281417/100000000000000) (99909782516137/100000000000000) (3996391301437/4000000000000) (49909782516137/50000000000000) (1996391301437/2000000000000) (750566769763/12500000000000) (600453415953/10000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7875/262144) = (7875/131072) by norm_num] at h6
  have h7 := trig_dbl (7875/131072) (49909782516137/50000000000000) (1996391301437/2000000000000) (750566769763/12500000000000) (600453415953/10000000000000) (99639455632323/100000000000000) (99639455711333/100000000000000) (49639455632323/50000000000000) (49639455711333/50000000000000) (11987399757667/100000000000000) (2996849941317/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7875/131072) = (7875/65536) by norm_num] at h7
  have h8 := trig_dbl (7875/65536) (49639455632323/50000000000000) (49639455711333/50000000000000) (11987399757667/100000000000000) (2996849941317/25000000000000) (49281511109467/50000000000000) (12320377816587/12500000000000) (24281511109467/25000000000000) (6070377816587/6250000000000) (4760383987341/20000000000000) (23801919989683/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7875/65536) = (7875/32768) by norm_num] at h8
  have h9 := trig_dbl (7875/32768) (24281511109467/25000000000000) (6070377816587/6250000000000) (4760383987341/20000000000000) (23801919989683/100000000000000) (94334685081467/100000000000000) (47167343150223/50000000000000) (44334685081467/50000000000000) (22167343150223/25000000000000) (46235726669579/100000000000000) (46235727071217/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7875/32768) = (7875/16384) by norm_num] at h9
  have h10 := trig_dbl (7875/16384) (44334685081467/50000000000000) (22167343150223/25000000000000) (46235726669579/100000000000000) (46235727071217/100000000000000) (39311286025457/50000000000000) (78622576374359/100000000000000) (14311286025457/25000000000000) (28622576374359/50000000000000) (40996927628171/50000000000000) (40996929111509/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7875/16384) = (7875/8192) by norm_num] at h10
  have h11 := trig_dbl (7875/8192) (14311286025457/25000000000000) (28622576374359/50000000000000) (40996927628171/50000000000000) (40996929111509/50000000000000) (3277006523239/10000000000000) (32770075132241/100000000000000) (-1722993476761/5000000000000) (-17229924867759/50000000000000) (46937500596137/50000000000000) (23468754692167/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7875/8192) = (7875/4096) by norm_num] at h11
  exact h11

theorem cs10_0_24 : ((2443488801721/25000000000000) ≤ Real.cos (6033/4096) ∧ Real.cos (6033/4096) ≤ (97739684119/1000000000000)) ∧ ((49760598227969/50000000000000) ≤ Real.sin (6033/4096) ∧ Real.sin (6033/4096) ≤ (3980848165251/4000000000000)) := by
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

theorem cs10_0_25 : ((-6915816056473/10000000000000) ≤ Real.cos (4781/2048) ∧ Real.cos (4781/2048) ≤ (-6915814672191/10000000000000)) ∧ ((2889193186861/4000000000000) ≤ Real.sin (4781/2048) ∧ Real.sin (4781/2048) ≤ (72229848859359/100000000000000)) := by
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

theorem cs10_0_26 : ((-753724914773/10000000000000) ≤ Real.cos (6743/4096) ∧ Real.cos (6743/4096) ≤ (-471077013003/6250000000000)) ∧ ((49857768392431/50000000000000) ≤ Real.sin (6743/4096) ∧ Real.sin (6743/4096) ≤ (49857774181279/50000000000000)) := by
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

theorem cs10_0_27 : ((-2692375077373/3125000000000) ≤ Real.cos (10687/4096) ∧ Real.cos (10687/4096) ≤ (-8615599050667/10000000000000)) ∧ ((25382784030147/50000000000000) ≤ Real.sin (10687/4096) ∧ Real.sin (10687/4096) ≤ (12691398241079/25000000000000)) := by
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

theorem cs10_0_28 : ((-2462254968823/10000000000000) ≤ Real.cos (7453/4096) ∧ Real.cos (7453/4096) ≤ (-6155632580687/25000000000000)) ∧ ((96921248210173/100000000000000) ≤ Real.sin (7453/4096) ∧ Real.sin (7453/4096) ≤ (96921263781361/100000000000000)) := by
  have h0 := trig_base (7453/8388608) (9999996053133/10000000000000) (49999980265669/50000000000000) (8884667181/10000000000000) (88846671817/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (7453/8388608) (9999996053133/10000000000000) (49999980265669/50000000000000) (8884667181/10000000000000) (88846671817/100000000000000) (3999996842507/4000000000000) (24999980265673/25000000000000) (1999996842507/2000000000000) (12499980265673/12500000000000) (88846636743/50000000000000) (177693273501/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/8388608) = (7453/4194304) by norm_num] at h1
  have h2 := trig_dbl (7453/4194304) (1999996842507/2000000000000) (12499980265673/12500000000000) (88846636743/50000000000000) (177693273501/100000000000000) (99999684250949/100000000000000) (49999842125509/50000000000000) (49999684250949/50000000000000) (24999842125509/25000000000000) (177692992953/50000000000000) (355385985937/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/4194304) = (7453/2097152) by norm_num] at h2
  have h3 := trig_dbl (7453/2097152) (49999684250949/50000000000000) (24999842125509/25000000000000) (177692992953/50000000000000) (355385985937/100000000000000) (99998737007783/100000000000000) (4999936850403/5000000000000) (49998737007783/50000000000000) (2499936850403/2500000000000) (7107674833/1000000000000) (177691870841/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/2097152) = (7453/1048576) by norm_num] at h3
  have h4 := trig_dbl (7453/1048576) (49998737007783/50000000000000) (2499936850403/2500000000000) (7107674833/1000000000000) (177691870841/25000000000000) (99994948094937/100000000000000) (49997474048023/50000000000000) (49994948094937/50000000000000) (24997474048023/25000000000000) (44421845589/3125000000000) (177687382373/12500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/1048576) = (7453/524288) by norm_num] at h4
  have h5 := trig_dbl (7453/524288) (49994948094937/50000000000000) (24997474048023/25000000000000) (44421845589/3125000000000) (177687382373/12500000000000) (99979793400617/100000000000000) (49989896702527/50000000000000) (49979793400617/50000000000000) (24989896702527/25000000000000) (710677716641/25000000000000) (28427108669/1000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/524288) = (7453/262144) by norm_num] at h5
  have h6 := trig_dbl (7453/262144) (49979793400617/50000000000000) (24989896702527/25000000000000) (710677716641/25000000000000) (28427108669/1000000000000) (49959594967367/50000000000000) (24979797488119/25000000000000) (24959594967367/25000000000000) (12479797488119/12500000000000) (2841562036171/50000000000000) (5683124073519/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/262144) = (7453/131072) by norm_num] at h6
  have h7 := trig_dbl (7453/131072) (24959594967367/25000000000000) (12479797488119/12500000000000) (2841562036171/50000000000000) (5683124073519/100000000000000) (99677020949601/100000000000000) (12459627627557/12500000000000) (49677020949601/50000000000000) (6209627627557/6250000000000) (2269575599919/20000000000000) (567393900299/5000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/131072) = (7453/65536) by norm_num] at h7
  have h8 := trig_dbl (7453/65536) (49677020949601/50000000000000) (6209627627557/6250000000000) (2269575599919/20000000000000) (567393900299/5000000000000) (98712256417083/100000000000000) (49356128349337/50000000000000) (48712256417083/50000000000000) (24356128349337/25000000000000) (901966036991/4000000000000) (11274575484813/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/65536) = (7453/32768) by norm_num] at h8
  have h9 := trig_dbl (7453/32768) (48712256417083/50000000000000) (24356128349337/25000000000000) (901966036991/4000000000000) (11274575484813/50000000000000) (18983071401949/20000000000000) (94915358107101/100000000000000) (8983071401949/10000000000000) (44915358107101/50000000000000) (8787360174681/20000000000000) (686512518981/1562500000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/32768) = (7453/16384) by norm_num] at h9
  have h10 := trig_dbl (7453/16384) (8983071401949/10000000000000) (44915358107101/50000000000000) (8787360174681/20000000000000) (686512518981/1562500000000) (80695571812513/100000000000000) (16139115151113/20000000000000) (30695571812513/50000000000000) (6139115151113/10000000000000) (39468741941901/50000000000000) (39468743212851/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/16384) = (7453/8192) by norm_num] at h10
  have h11 := trig_dbl (7453/8192) (30695571812513/50000000000000) (6139115151113/10000000000000) (39468741941901/50000000000000) (39468743212851/50000000000000) (7537745031177/20000000000000) (18844367419313/50000000000000) (-2462254968823/10000000000000) (-6155632580687/25000000000000) (96921248210173/100000000000000) (96921263781361/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/8192) = (7453/4096) by norm_num] at h11
  exact h11

theorem cs10_0_29 : ((-48347616895719/50000000000000) ≤ Real.cos (2953/1024) ∧ Real.cos (2953/1024) ≤ (-48347614176219/50000000000000)) ∧ ((25495719172047/100000000000000) ≤ Real.sin (2953/1024) ∧ Real.sin (2953/1024) ≤ (6373935421969/25000000000000)) := by
  have h0 := trig_base (2953/4194304) (49999987607837/50000000000000) (99999975215677/100000000000000) (7040500059/10000000000000) (35202500297/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2953/4194304) (49999987607837/50000000000000) (99999975215677/100000000000000) (7040500059/10000000000000) (35202500297/50000000000000) (49999975215677/50000000000000) (99999950431361/100000000000000) (24999975215677/25000000000000) (49999950431361/50000000000000) (140809966281/100000000000000) (14080996629/10000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2953/4194304) = (2953/2097152) by norm_num] at h1
  have h2 := trig_dbl (2953/2097152) (24999975215677/25000000000000) (49999950431361/50000000000000) (140809966281/100000000000000) (14080996629/10000000000000) (49999900862757/50000000000000) (99999801725543/100000000000000) (24999900862757/25000000000000) (49999801725543/50000000000000) (281619653371/100000000000000) (28161965339/10000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2953/2097152) = (2953/1048576) by norm_num] at h2
  have h3 := trig_dbl (2953/1048576) (24999900862757/25000000000000) (49999801725543/50000000000000) (281619653371/100000000000000) (28161965339/10000000000000) (24999801725907/25000000000000) (19999841380749/20000000000000) (12499801725907/12500000000000) (9999841380749/10000000000000) (281618536611/50000000000000) (563237073261/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2953/1048576) = (2953/524288) by norm_num] at h3
  have h4 := trig_dbl (2953/524288) (12499801725907/12500000000000) (9999841380749/10000000000000) (281618536611/50000000000000) (563237073261/100000000000000) (12499603454959/12500000000000) (99996827640141/100000000000000) (6249603454959/6250000000000) (49996827640141/50000000000000) (140807034799/12500000000000) (563228139237/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2953/524288) = (2953/262144) by norm_num] at h4
  have h5 := trig_dbl (2953/262144) (6249603454959/6250000000000) (49996827640141/50000000000000) (140807034799/12500000000000) (563228139237/50000000000000) (49993655480621/50000000000000) (99987310963119/100000000000000) (24993655480621/25000000000000) (49987310963119/50000000000000) (90110784631/4000000000000) (2252769615961/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2953/262144) = (2953/131072) by norm_num] at h5
  have h6 := trig_dbl (2953/131072) (24993655480621/25000000000000) (49987310963119/50000000000000) (90110784631/4000000000000) (2252769615961/100000000000000) (24987312571359/25000000000000) (99949250292943/100000000000000) (12487312571359/12500000000000) (49949250292943/50000000000000) (4504395812311/100000000000000) (4504395812853/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2953/131072) = (2953/65536) by norm_num] at h6
  have h7 := trig_dbl (2953/65536) (12487312571359/12500000000000) (49949250292943/50000000000000) (4504395812311/100000000000000) (4504395812853/100000000000000) (19959420832617/20000000000000) (99797104193083/100000000000000) (9959420832617/10000000000000) (49797104193083/50000000000000) (8999647752551/100000000000000) (2249911938747/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2953/65536) = (2953/32768) by norm_num] at h7
  have h8 := trig_dbl (2953/32768) (9959420832617/10000000000000) (49797104193083/50000000000000) (8999647752551/100000000000000) (2249911938747/25000000000000) (19838012664233/20000000000000) (99190063440671/100000000000000) (9838012664233/10000000000000) (49190063440671/50000000000000) (8963127931297/50000000000000) (2240781984781/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2953/32768) = (2953/16384) by norm_num] at h8
  have h9 := trig_dbl (2953/16384) (9838012664233/10000000000000) (49190063440671/50000000000000) (8963127931297/50000000000000) (2240781984781/12500000000000) (12098311647701/12500000000000) (9678649365189/10000000000000) (5848311647701/6250000000000) (4678649365189/5000000000000) (2204484152481/6250000000000) (35271746556189/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2953/16384) = (2953/8192) by norm_num] at h9
  have h10 := trig_dbl (2953/8192) (5848311647701/6250000000000) (4678649365189/5000000000000) (2204484152481/6250000000000) (35271746556189/100000000000000) (43779518884653/50000000000000) (43779519764767/50000000000000) (18779518884653/25000000000000) (18779519764767/25000000000000) (66009652972169/100000000000000) (66009653853689/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2953/8192) = (2953/4096) by norm_num] at h10
  have h11 := trig_dbl (2953/4096) (18779518884653/25000000000000) (18779519764767/25000000000000) (66009652972169/100000000000000) (66009653853689/100000000000000) (28213626363123/50000000000000) (14106814503811/25000000000000) (3213626363123/25000000000000) (1606814503811/12500000000000) (99170361964819/100000000000000) (99170367936863/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2953/4096) = (2953/2048) by norm_num] at h11
  have h12 := trig_dbl (2953/2048) (3213626363123/25000000000000) (1606814503811/12500000000000) (99170361964819/100000000000000) (99170367936863/100000000000000) (1652383104281/100000000000000) (1652385823781/100000000000000) (-48347616895719/50000000000000) (-48347614176219/50000000000000) (25495719172047/100000000000000) (6373935421969/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2953/2048) = (2953/1024) by norm_num] at h12
  exact h12

theorem cs10_0_30 : ((-1280308556799/3125000000000) ≤ Real.cos (8163/4096) ∧ Real.cos (8163/4096) ≤ (-20484926668039/50000000000000)) ∧ ((1824441595441/2000000000000) ≤ Real.sin (8163/4096) ∧ Real.sin (8163/4096) ≤ (91222099259167/100000000000000)) := by
  have h0 := trig_base (8163/8388608) (49999976326643/50000000000000) (6249997040831/6250000000000) (97310527697/100000000000000) (24327631927/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (8163/8388608) (49999976326643/50000000000000) (6249997040831/6250000000000) (97310527697/100000000000000) (24327631927/25000000000000) (49999952653297/50000000000000) (19999981061323/20000000000000) (24999952653297/25000000000000) (9999981061323/10000000000000) (194620963247/100000000000000) (19462096327/10000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/8388608) = (8163/4194304) by norm_num] at h1
  have h2 := trig_dbl (8163/4194304) (24999952653297/25000000000000) (9999981061323/10000000000000) (194620963247/100000000000000) (19462096327/10000000000000) (49999810613367/50000000000000) (99999621226819/100000000000000) (24999810613367/25000000000000) (49999621226819/50000000000000) (389241189321/100000000000000) (48655148671/12500000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/4194304) = (8163/2097152) by norm_num] at h2
  have h3 := trig_dbl (8163/2097152) (24999810613367/25000000000000) (49999621226819/50000000000000) (389241189321/100000000000000) (48655148671/12500000000000) (49999242456337/50000000000000) (19999696982603/20000000000000) (24999242456337/25000000000000) (9999696982603/10000000000000) (31139059251/4000000000000) (194619120343/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/2097152) = (8163/1048576) by norm_num] at h3
  have h4 := trig_dbl (8163/1048576) (24999242456337/25000000000000) (9999696982603/10000000000000) (31139059251/4000000000000) (194619120343/25000000000000) (19998787948503/20000000000000) (2499848493597/2500000000000) (9998787948503/10000000000000) (1249848493597/1250000000000) (311381156831/20000000000000) (1556905784361/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/1048576) = (8163/524288) by norm_num] at h4
  have h5 := trig_dbl (8163/524288) (9998787948503/10000000000000) (1249848493597/1250000000000) (311381156831/20000000000000) (1556905784361/100000000000000) (12496970054891/12500000000000) (99975760444589/100000000000000) (6246970054891/6250000000000) (49975760444589/50000000000000) (389179269789/12500000000000) (311343415881/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/524288) = (8163/262144) by norm_num] at h5
  have h6 := trig_dbl (8163/262144) (6246970054891/6250000000000) (49975760444589/50000000000000) (389179269789/12500000000000) (311343415881/10000000000000) (24975766314691/25000000000000) (49951532640299/50000000000000) (12475766314691/12500000000000) (24951532640299/25000000000000) (6223849585551/100000000000000) (1555962396807/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/262144) = (8163/131072) by norm_num] at h6
  have h7 := trig_dbl (8163/131072) (12475766314691/12500000000000) (24951532640299/25000000000000) (6223849585551/100000000000000) (1555962396807/25000000000000) (49806318444409/50000000000000) (49806318487993/50000000000000) (24806318444409/25000000000000) (24806318487993/25000000000000) (12423566881139/100000000000000) (12423566889923/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/131072) = (8163/65536) by norm_num] at h7
  have h8 := trig_dbl (8163/65536) (24806318444409/25000000000000) (24806318487993/25000000000000) (12423566881139/100000000000000) (12423566889923/100000000000000) (24614137390617/25000000000000) (98456549908439/100000000000000) (12114137390617/12500000000000) (48456549908439/50000000000000) (4930927300303/20000000000000) (12327318281133/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/65536) = (8163/32768) by norm_num] at h8
  have h9 := trig_dbl (8163/32768) (12114137390617/12500000000000) (48456549908439/50000000000000) (4930927300303/20000000000000) (12327318281133/50000000000000) (23480371954999/25000000000000) (46960744580581/50000000000000) (10980371954999/12500000000000) (21960744580581/25000000000000) (47787144623211/100000000000000) (9557429016431/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/32768) = (8163/16384) by norm_num] at h9
  have h10 := trig_dbl (8163/16384) (10980371954999/12500000000000) (21960744580581/25000000000000) (47787144623211/100000000000000) (9557429016431/20000000000000) (38581941846441/50000000000000) (77163888405363/100000000000000) (13581941846441/25000000000000) (27163888405363/50000000000000) (83955299620829/100000000000000) (335821211963/400000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/16384) = (8163/8192) by norm_num] at h10
  have h11 := trig_dbl (8163/8192) (13581941846441/25000000000000) (27163888405363/50000000000000) (83955299620829/100000000000000) (335821211963/400000000000) (1844691443201/6250000000000) (29515073331961/100000000000000) (-1280308556799/3125000000000) (-20484926668039/50000000000000) (1824441595441/2000000000000) (91222099259167/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/8192) = (8163/4096) by norm_num] at h11
  exact h11

theorem cs10_0_31 : ((-12498224566761/12500000000000) ≤ Real.cos (12937/4096) ∧ Real.cos (12937/4096) ≤ (-24996449006687/25000000000000)) ∧ ((-337081177547/20000000000000) ≤ Real.sin (12937/4096) ∧ Real.sin (12937/4096) ≤ (-842687812449/50000000000000)) := by
  have h0 := trig_base (12937/16777216) (99999970269829/100000000000000) (49999985134917/50000000000000) (38555260651/50000000000000) (77110521307/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (12937/16777216) (99999970269829/100000000000000) (49999985134917/50000000000000) (38555260651/50000000000000) (77110521307/100000000000000) (49999970269833/50000000000000) (99999940539677/100000000000000) (24999970269833/25000000000000) (49999940539677/50000000000000) (154220996753/100000000000000) (38555249191/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/16777216) = (12937/8388608) by norm_num] at h1
  have h2 := trig_dbl (12937/8388608) (24999970269833/25000000000000) (49999940539677/50000000000000) (154220996753/100000000000000) (38555249191/25000000000000) (19999952431761/20000000000000) (1999995243177/2000000000000) (9999952431761/10000000000000) (999995243177/1000000000000) (19277601669/6250000000000) (308441626727/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/8388608) = (12937/4194304) by norm_num] at h2
  have h3 := trig_dbl (12937/4194304) (9999952431761/10000000000000) (999995243177/1000000000000) (19277601669/6250000000000) (308441626727/100000000000000) (49999524318741/50000000000000) (99999048637663/100000000000000) (24999524318741/25000000000000) (49999048637663/50000000000000) (308440159501/50000000000000) (12337606381/2000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/4194304) = (12937/2097152) by norm_num] at h3
  have h4 := trig_dbl (12937/2097152) (24999524318741/25000000000000) (49999048637663/50000000000000) (308440159501/50000000000000) (12337606381/2000000000000) (99996194586131/100000000000000) (12499524323357/12500000000000) (49996194586131/50000000000000) (6249524323357/6250000000000) (1233737162931/100000000000000) (154217145379/12500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/2097152) = (12937/1048576) by norm_num] at h4
  have h5 := trig_dbl (12937/1048576) (49996194586131/50000000000000) (6249524323357/6250000000000) (1233737162931/100000000000000) (154217145379/12500000000000) (9998477892377/10000000000000) (99984778926671/100000000000000) (4998477892377/5000000000000) (49984778926671/50000000000000) (2467286530641/100000000000000) (7710270409/312500000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/1048576) = (12937/524288) by norm_num] at h5
  have h6 := trig_dbl (12937/524288) (4998477892377/5000000000000) (49984778926671/50000000000000) (2467286530641/100000000000000) (7710270409/312500000000) (49969562481163/50000000000000) (99939124973927/100000000000000) (24969562481163/25000000000000) (49939124973927/50000000000000) (4933070871027/100000000000000) (308316929487/6250000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/524288) = (12937/262144) by norm_num] at h6
  have h7 := trig_dbl (12937/262144) (24969562481163/25000000000000) (49939124973927/50000000000000) (4933070871027/100000000000000) (308316929487/6250000000000) (6234790505007/6250000000000) (4987832406323/5000000000000) (3109790505007/3125000000000) (2487832406323/2500000000000) (9854129707049/100000000000000) (9854129710867/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/262144) = (12937/131072) by norm_num] at h7
  have h8 := trig_dbl (12937/131072) (3109790505007/3125000000000) (2487832406323/2500000000000) (9854129707049/100000000000000) (9854129710867/100000000000000) (24757240281681/25000000000000) (19805792262243/20000000000000) (12257240281681/12500000000000) (9805792262243/10000000000000) (2451542319847/12500000000000) (3922467716929/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/131072) = (12937/65536) by norm_num] at h8
  have h9 := trig_dbl (12937/65536) (12257240281681/12500000000000) (9805792262243/10000000000000) (2451542319847/12500000000000) (3922467716929/20000000000000) (12019195145829/12500000000000) (19230712378053/20000000000000) (5769195145829/6250000000000) (9230712378053/10000000000000) (7692580678419/20000000000000) (38462903587561/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/65536) = (12937/32768) by norm_num] at h9
  have h10 := trig_dbl (12937/32768) (5769195145829/6250000000000) (9230712378053/10000000000000) (7692580678419/20000000000000) (38462903587561/100000000000000) (85206048334481/100000000000000) (85206051006341/100000000000000) (35206048334481/50000000000000) (35206051006341/50000000000000) (17751999643533/25000000000000) (8876000006039/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/32768) = (12937/16384) by norm_num] at h10
  have h11 := trig_dbl (12937/16384) (35206048334481/50000000000000) (35206051006341/50000000000000) (17751999643533/25000000000000) (8876000006039/12500000000000) (6197329196649/12500000000000) (12394660274611/25000000000000) (-52670803351/6250000000000) (-105339725389/12500000000000) (3999857647897/4000000000000) (49998225431183/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/16384) = (12937/8192) by norm_num] at h11
  have h12 := trig_dbl (12937/8192) (-52670803351/6250000000000) (-105339725389/12500000000000) (3999857647897/4000000000000) (49998225431183/50000000000000) (1775433239/25000000000000) (3550993313/50000000000000) (-12498224566761/12500000000000) (-24996449006687/25000000000000) (-337081177547/20000000000000) (-842687812449/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/8192) = (12937/4096) by norm_num] at h12
  exact h12

theorem cs10_0_32 : ((-658395524799/2000000000000) ≤ Real.cos (61/32) ∧ Real.cos (61/32) ≤ (-16459878076187/50000000000000)) ∧ ((18885218156301/20000000000000) ≤ Real.sin (61/32) ∧ Real.sin (61/32) ≤ (94426108332449/100000000000000)) := by
  have h := trig_dbl (61/64) (14478456383543/25000000000000) (14478458551373/25000000000000) (81522926443349/100000000000000) (81522929389723/100000000000000) (1341604475201/4000000000000) (33540121923813/100000000000000) (-658395524799/2000000000000) (-16459878076187/50000000000000) (18885218156301/20000000000000) (94426108332449/100000000000000) cs10_0_14.1 cs10_0_14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/64) = (61/32) by norm_num] at h
  exact h

theorem cs10_0_33 : ((-49638320547991/50000000000000) ≤ Real.cos (12375/4096) ∧ Real.cos (12375/4096) ≤ (-49638318992249/50000000000000)) ∧ ((12006186418329/100000000000000) ≤ Real.sin (12375/4096) ∧ Real.sin (12375/4096) ≤ (480248527087/4000000000000)) := by
  have h0 := trig_base (12375/16777216) (49999986398379/50000000000000) (49999986398381/50000000000000) (73760741219/100000000000000) (73760741223/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (12375/16777216) (49999986398379/50000000000000) (49999986398381/50000000000000) (73760741219/100000000000000) (73760741223/100000000000000) (99999945593523/100000000000000) (24999986398383/25000000000000) (49999945593523/50000000000000) (12499986398383/12500000000000) (147521442307/100000000000000) (36880360579/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/16777216) = (12375/8388608) by norm_num] at h1
  have h2 := trig_dbl (12375/8388608) (49999945593523/50000000000000) (12499986398383/12500000000000) (147521442307/100000000000000) (36880360579/25000000000000) (9999978237421/10000000000000) (99999782374247/100000000000000) (4999978237421/5000000000000) (49999782374247/50000000000000) (295042563569/100000000000000) (73760640897/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/8388608) = (12375/4194304) by norm_num] at h2
  have h3 := trig_dbl (12375/4194304) (4999978237421/5000000000000) (49999782374247/50000000000000) (295042563569/100000000000000) (73760640897/25000000000000) (49999564749367/50000000000000) (99999129498883/100000000000000) (24999564749367/25000000000000) (49999129498883/50000000000000) (590082558783/100000000000000) (295041279411/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/4194304) = (12375/2097152) by norm_num] at h3
  have h4 := trig_dbl (12375/2097152) (24999564749367/25000000000000) (49999129498883/50000000000000) (590082558783/100000000000000) (295041279411/50000000000000) (49998259012623/50000000000000) (99996518025843/100000000000000) (24998259012623/25000000000000) (49996518025843/50000000000000) (1180144570861/100000000000000) (1180144570943/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/2097152) = (12375/1048576) by norm_num] at h4
  have h5 := trig_dbl (12375/1048576) (24998259012623/25000000000000) (49996518025843/50000000000000) (1180144570861/100000000000000) (1180144570943/100000000000000) (99986072585949/100000000000000) (49993036294169/50000000000000) (49986072585949/50000000000000) (24993036294169/25000000000000) (2360124772377/100000000000000) (2360124772571/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/1048576) = (12375/524288) by norm_num] at h5
  have h6 := trig_dbl (12375/524288) (49986072585949/50000000000000) (24993036294169/25000000000000) (2360124772377/100000000000000) (2360124772571/100000000000000) (9994429810271/10000000000000) (12493037264033/12500000000000) (4994429810271/5000000000000) (6243037264033/6250000000000) (4718934727357/100000000000000) (4718934727971/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/524288) = (12375/262144) by norm_num] at h6
  have h7 := trig_dbl (12375/262144) (4994429810271/5000000000000) (6243037264033/6250000000000) (4718934727357/100000000000000) (4718934727971/100000000000000) (49888658259447/50000000000000) (24944329139267/25000000000000) (24888658259447/25000000000000) (12444329139267/12500000000000) (9427355310013/100000000000000) (2356838828261/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/262144) = (12375/131072) by norm_num] at h7
  have h8 := trig_dbl (12375/131072) (24888658259447/25000000000000) (12444329139267/12500000000000) (9427355310013/100000000000000) (2356838828261/25000000000000) (49555624796443/50000000000000) (99111249744903/100000000000000) (24555624796443/25000000000000) (49111249744903/50000000000000) (18770737968103/100000000000000) (9385368994267/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/131072) = (12375/65536) by norm_num] at h8
  have h9 := trig_dbl (12375/65536) (24555624796443/25000000000000) (49111249744903/50000000000000) (18770737968103/100000000000000) (9385368994267/50000000000000) (96476593462989/100000000000000) (385906376241/400000000000) (46476593462989/50000000000000) (185906376241/200000000000) (18437087947883/50000000000000) (18437088025021/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/65536) = (12375/32768) by norm_num] at h9
  have h10 := trig_dbl (12375/32768) (46476593462989/50000000000000) (185906376241/200000000000) (18437087947883/50000000000000) (18437088025021/50000000000000) (43201474798479/50000000000000) (86402951817651/100000000000000) (18201474798479/25000000000000) (36402951817651/50000000000000) (6855144329561/10000000000000) (53555815987/78125000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/32768) = (12375/16384) by norm_num] at h10
  have h11 := trig_dbl (12375/16384) (18201474798479/25000000000000) (36402951817651/50000000000000) (6855144329561/10000000000000) (53555815987/78125000000) (26503494787173/50000000000000) (53006996041529/100000000000000) (1503494787173/25000000000000) (3006996041529/50000000000000) (3119343418861/3125000000000) (99818997193203/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/16384) = (12375/8192) by norm_num] at h11
  have h12 := trig_dbl (12375/8192) (1503494787173/25000000000000) (3006996041529/50000000000000) (3119343418861/3125000000000) (99818997193203/100000000000000) (361679452009/100000000000000) (361681007751/100000000000000) (-49638320547991/50000000000000) (-49638318992249/50000000000000) (12006186418329/100000000000000) (480248527087/4000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/8192) = (12375/4096) by norm_num] at h12
  exact h12

theorem cs10_0_34 : ((112256636543/10000000000000) ≤ Real.cos (1597/1024) ∧ Real.cos (1597/1024) ≤ (280645401299/25000000000000)) ∧ ((49996845828781/50000000000000) ≤ Real.sin (1597/1024) ∧ Real.sin (1597/1024) ≤ (9999370126489/10000000000000)) := by
  have h := trig_dbl (1597/2048) (35553228820571/50000000000000) (35553231499611/50000000000000) (14062533133377/20000000000000) (70312667124213/100000000000000) (10112256636543/20000000000000) (25280645401299/50000000000000) (112256636543/10000000000000) (280645401299/25000000000000) (49996845828781/50000000000000) (9999370126489/10000000000000) cs10_0_12.1 cs10_0_12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/2048) = (1597/1024) by norm_num] at h
  exact h

theorem cs10_0_35 : ((-39201367226407/50000000000000) ≤ Real.cos (10125/4096) ∧ Real.cos (10125/4096) ≤ (-39201361613153/50000000000000)) ∧ ((1939769561419/3125000000000) ≤ Real.sin (10125/4096) ∧ Real.sin (10125/4096) ≤ (62072644690061/100000000000000)) := by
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

theorem cs10_0_36 : ((-31513049474041/50000000000000) ≤ Real.cos (9227/4096) ∧ Real.cos (9227/4096) ≤ (-15756520882047/25000000000000)) ∧ ((77638329983969/100000000000000) ≤ Real.sin (9227/4096) ∧ Real.sin (9227/4096) ≤ (38819174675519/50000000000000)) := by
  have h0 := trig_base (9227/16777216) (12499998109567/12500000000000) (49999992438269/50000000000000) (54997202961/100000000000000) (54997202963/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (9227/16777216) (12499998109567/12500000000000) (49999992438269/50000000000000) (54997202961/100000000000000) (54997202963/100000000000000) (49999984876537/50000000000000) (99999969753079/100000000000000) (24999984876537/25000000000000) (49999969753079/50000000000000) (109994389287/100000000000000) (27498597323/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/16777216) = (9227/8388608) by norm_num] at h1
  have h2 := trig_dbl (9227/8388608) (24999984876537/25000000000000) (49999969753079/50000000000000) (109994389287/100000000000000) (27498597323/25000000000000) (24999969753083/25000000000000) (99999879012353/100000000000000) (12499969753083/12500000000000) (49999879012353/50000000000000) (109994322747/50000000000000) (43997729101/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/8388608) = (9227/4194304) by norm_num] at h2
  have h3 := trig_dbl (9227/4194304) (12499969753083/12500000000000) (49999879012353/50000000000000) (109994322747/50000000000000) (43997729101/20000000000000) (99999516049913/100000000000000) (49999758024999/50000000000000) (49999516049913/50000000000000) (24999758024999/25000000000000) (439976226351/100000000000000) (219988113187/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/4194304) = (9227/2097152) by norm_num] at h3
  have h4 := trig_dbl (9227/2097152) (49999516049913/50000000000000) (24999758024999/25000000000000) (439976226351/100000000000000) (219988113187/50000000000000) (4999903210451/5000000000000) (99998064209361/100000000000000) (2499903210451/2500000000000) (49998064209361/50000000000000) (21998598391/2500000000000) (879943935689/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/2097152) = (9227/1048576) by norm_num] at h4
  have h5 := trig_dbl (9227/1048576) (2499903210451/2500000000000) (49998064209361/50000000000000) (21998598391/2500000000000) (879943935689/100000000000000) (99992256985971/100000000000000) (12499032123417/12500000000000) (49992256985971/50000000000000) (6249032123417/6250000000000) (879909867889/50000000000000) (1759819735889/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/1048576) = (9227/524288) by norm_num] at h5
  have h6 := trig_dbl (9227/524288) (49992256985971/50000000000000) (6249032123417/6250000000000) (879909867889/50000000000000) (1759819735889/100000000000000) (49984515171027/50000000000000) (49984515173757/50000000000000) (24984515171027/25000000000000) (24984515173757/25000000000000) (3519094419199/100000000000000) (1759547209759/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/524288) = (9227/262144) by norm_num] at h6
  have h7 := trig_dbl (9227/262144) (24984515171027/25000000000000) (24984515173757/25000000000000) (3519094419199/100000000000000) (1759547209759/50000000000000) (24969039933251/25000000000000) (6242259984677/6250000000000) (12469039933251/12500000000000) (3117259984677/3125000000000) (351691471619/5000000000000) (7033829433787/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/262144) = (9227/131072) by norm_num] at h7
  have h8 := trig_dbl (9227/131072) (12469039933251/12500000000000) (3117259984677/3125000000000) (351691471619/5000000000000) (7033829433787/100000000000000) (19901050477697/20000000000000) (99505252475581/100000000000000) (9901050477697/10000000000000) (49505252475581/50000000000000) (14032816012163/100000000000000) (1754102002639/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/131072) = (9227/65536) by norm_num] at h8
  have h9 := trig_dbl (9227/65536) (9901050477697/10000000000000) (49505252475581/50000000000000) (14032816012163/100000000000000) (1754102002639/12500000000000) (98030800561903/100000000000000) (98030800906841/100000000000000) (48030800561903/50000000000000) (48030800906841/50000000000000) (6946980984033/25000000000000) (13893962001371/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/65536) = (9227/32768) by norm_num] at h9
  have h10 := trig_dbl (9227/32768) (48030800561903/50000000000000) (48030800906841/50000000000000) (6946980984033/25000000000000) (13893962001371/50000000000000) (23069578026173/25000000000000) (11534789178763/12500000000000) (10569578026173/12500000000000) (5284789178763/6250000000000) (53387049304227/100000000000000) (26693524907803/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/32768) = (9227/16384) by norm_num] at h10
  have h11 := trig_dbl (9227/16384) (10569578026173/12500000000000) (5284789178763/6250000000000) (53387049304227/100000000000000) (26693524907803/50000000000000) (71498226976869/100000000000000) (14299646291953/20000000000000) (21498226976869/50000000000000) (4299646291953/10000000000000) (90284573313307/100000000000000) (90284577008511/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/16384) = (9227/8192) by norm_num] at h11
  have h12 := trig_dbl (9227/8192) (21498226976869/50000000000000) (4299646291953/10000000000000) (90284573313307/100000000000000) (90284577008511/100000000000000) (18486950525959/100000000000000) (9243479117953/50000000000000) (-31513049474041/50000000000000) (-15756520882047/25000000000000) (77638329983969/100000000000000) (38819174675519/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/8192) = (9227/4096) by norm_num] at h12
  exact h12

theorem cs10_0_37 : ((-22734929295289/25000000000000) ≤ Real.cos (14625/4096) ∧ Real.cos (14625/4096) ≤ (-22734925548951/25000000000000)) ∧ ((-41592917210857/100000000000000) ≤ Real.sin (14625/4096) ∧ Real.sin (14625/4096) ≤ (-4159287698151/10000000000000)) := by
  have h0 := trig_base (14625/16777216) (99999962005389/100000000000000) (24999990501349/25000000000000) (4358589097/5000000000000) (87171781947/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (14625/16777216) (99999962005389/100000000000000) (24999990501349/25000000000000) (4358589097/5000000000000) (87171781947/100000000000000) (12499990501349/12500000000000) (99999924010807/100000000000000) (6249990501349/6250000000000) (49999924010807/50000000000000) (87171748819/50000000000000) (174343497653/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/16777216) = (14625/8388608) by norm_num] at h1
  have h2 := trig_dbl (14625/8388608) (6249990501349/6250000000000) (49999924010807/50000000000000) (87171748819/50000000000000) (174343497653/100000000000000) (49999848021699/50000000000000) (99999696043459/100000000000000) (24999848021699/25000000000000) (49999696043459/50000000000000) (348686465347/100000000000000) (174343232689/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/8388608) = (14625/4194304) by norm_num] at h2
  have h3 := trig_dbl (14625/4194304) (24999848021699/25000000000000) (49999696043459/50000000000000) (348686465347/100000000000000) (174343232689/50000000000000) (99998784177287/100000000000000) (24999696044383/25000000000000) (49998784177287/50000000000000) (12499696044383/12500000000000) (697368691271/100000000000000) (139473738267/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/4194304) = (14625/2097152) by norm_num] at h3
  have h4 := trig_dbl (14625/2097152) (49998784177287/50000000000000) (12499696044383/12500000000000) (697368691271/100000000000000) (139473738267/20000000000000) (24998784192069/25000000000000) (99995136769257/100000000000000) (12498784192069/12500000000000) (49995136769257/50000000000000) (697351733737/50000000000000) (139470346761/10000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/2097152) = (14625/1048576) by norm_num] at h4
  have h5 := trig_dbl (14625/1048576) (12498784192069/12500000000000) (49995136769257/50000000000000) (697351733737/50000000000000) (139470346761/10000000000000) (12497568502393/12500000000000) (99980548023069/100000000000000) (6247568502393/6250000000000) (49980548023069/50000000000000) (1394567812151/50000000000000) (2789135624629/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/1048576) = (14625/524288) by norm_num] at h5
  have h6 := trig_dbl (14625/524288) (6247568502393/6250000000000) (49980548023069/50000000000000) (1394567812151/50000000000000) (2789135624629/100000000000000) (49961103605879/50000000000000) (99922207227453/100000000000000) (24961103605879/25000000000000) (49922207227453/50000000000000) (5576101080093/100000000000000) (1115220216237/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/524288) = (14625/262144) by norm_num] at h6
  have h7 := trig_dbl (14625/262144) (24961103605879/25000000000000) (49922207227453/50000000000000) (5576101080093/100000000000000) (1115220216237/20000000000000) (24922267728937/25000000000000) (99689070978431/100000000000000) (12422267728937/12500000000000) (49689070978431/50000000000000) (2783712735541/25000000000000) (5567425473923/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/262144) = (14625/131072) by norm_num] at h7
  have h8 := trig_dbl (14625/131072) (12422267728937/12500000000000) (49689070978431/50000000000000) (2783712735541/25000000000000) (5567425473923/50000000000000) (98760150738809/100000000000000) (98760150987983/100000000000000) (48760150738809/50000000000000) (48760150987983/50000000000000) (11065607962029/50000000000000) (22131215963271/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/131072) = (14625/65536) by norm_num] at h8
  have h9 := trig_dbl (14625/65536) (48760150738809/50000000000000) (48760150987983/50000000000000) (11065607962029/50000000000000) (22131215963271/100000000000000) (19020418400571/20000000000000) (23775523243709/25000000000000) (9020418400571/10000000000000) (11275523243709/12500000000000) (43164856979607/100000000000000) (43164857276671/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/65536) = (14625/32768) by norm_num] at h9
  have h10 := trig_dbl (14625/32768) (9020418400571/10000000000000) (11275523243709/12500000000000) (43164856979607/100000000000000) (43164857276671/100000000000000) (81367948121359/100000000000000) (81367951628431/100000000000000) (31367948121359/50000000000000) (31367951628431/50000000000000) (19468253507843/25000000000000) (38936508122759/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/32768) = (14625/16384) by norm_num] at h10
  have h11 := trig_dbl (14625/16384) (31367948121359/50000000000000) (31367951628431/50000000000000) (19468253507843/25000000000000) (38936508122759/50000000000000) (3935792677377/10000000000000) (2459870973409/6250000000000) (-1064207322623/5000000000000) (-665129026591/3125000000000) (97708666567597/100000000000000) (48854340134989/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/16384) = (14625/8192) by norm_num] at h11
  have h12 := trig_dbl (14625/8192) (-1064207322623/5000000000000) (-665129026591/3125000000000) (97708666567597/100000000000000) (48854340134989/50000000000000) (2265070704711/50000000000000) (2265074451049/50000000000000) (-22734929295289/25000000000000) (-22734925548951/25000000000000) (-41592917210857/100000000000000) (-4159287698151/10000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/8192) = (14625/4096) by norm_num] at h12
  exact h12

theorem cs10_0_38 : ((-42828070872289/50000000000000) ≤ Real.cos (10647/4096) ∧ Real.cos (10647/4096) ≤ (-10707016607727/12500000000000)) ∧ ((1290112675809/2500000000000) ≤ Real.sin (10647/4096) ∧ Real.sin (10647/4096) ≤ (25802262598491/50000000000000)) := by
  have h0 := trig_base (10647/16777216) (19999995972693/20000000000000) (99999979863467/100000000000000) (63461061031/100000000000000) (31730530517/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (10647/16777216) (19999995972693/20000000000000) (99999979863467/100000000000000) (63461061031/100000000000000) (31730530517/50000000000000) (49999979863467/50000000000000) (99999959726939/100000000000000) (24999979863467/25000000000000) (49999959726939/50000000000000) (15865262063/12500000000000) (126922096511/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/16777216) = (10647/8388608) by norm_num] at h1
  have h2 := trig_dbl (10647/8388608) (24999979863467/25000000000000) (49999959726939/50000000000000) (15865262063/12500000000000) (126922096511/100000000000000) (499999194539/500000000000) (99999838907821/100000000000000) (249999194539/250000000000) (49999838907821/50000000000000) (126921994273/50000000000000) (253843988561/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/8388608) = (10647/4194304) by norm_num] at h2
  have h3 := trig_dbl (10647/4194304) (249999194539/250000000000) (49999838907821/50000000000000) (126921994273/50000000000000) (253843988561/100000000000000) (49999677816119/50000000000000) (99999355632323/100000000000000) (24999677816119/25000000000000) (49999355632323/50000000000000) (2538431707/500000000000) (507686341431/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/4194304) = (10647/2097152) by norm_num] at h3
  have h4 := trig_dbl (10647/2097152) (24999677816119/25000000000000) (49999355632323/50000000000000) (2538431707/500000000000) (507686341431/100000000000000) (2499935563639/2500000000000) (99997422545901/100000000000000) (1249935563639/1250000000000) (49997422545901/50000000000000) (1015359597331/100000000000000) (253839899349/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/2097152) = (10647/1048576) by norm_num] at h4
  have h5 := trig_dbl (10647/1048576) (1249935563639/1250000000000) (49997422545901/50000000000000) (1015359597331/100000000000000) (253839899349/25000000000000) (9998969044797/10000000000000) (19997938089867/20000000000000) (4998969044797/5000000000000) (9997938089867/10000000000000) (2030614512937/100000000000000) (1015307256541/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/1048576) = (10647/524288) by norm_num] at h5
  have h6 := trig_dbl (10647/524288) (4998969044797/5000000000000) (9997938089867/10000000000000) (2030614512937/100000000000000) (1015307256541/50000000000000) (49979383021677/50000000000000) (49979383024407/50000000000000) (24979383021677/25000000000000) (24979383024407/25000000000000) (812078327367/20000000000000) (1015097909309/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/524288) = (10647/262144) by norm_num] at h6
  have h7 := trig_dbl (10647/262144) (24979383021677/25000000000000) (24979383024407/25000000000000) (812078327367/20000000000000) (1015097909309/25000000000000) (99835132182983/100000000000000) (49917566102403/50000000000000) (49835132182983/50000000000000) (24917566102403/25000000000000) (8114086233161/100000000000000) (162281724697/2000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/262144) = (10647/131072) by norm_num] at h7
  have h8 := trig_dbl (10647/131072) (49835132182983/50000000000000) (24917566102403/25000000000000) (8114086233161/100000000000000) (162281724697/2000000000000) (19868323197563/20000000000000) (4967080803741/5000000000000) (9868323197563/10000000000000) (2467080803741/2500000000000) (4043665599737/25000000000000) (8087331204699/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/131072) = (10647/65536) by norm_num] at h8
  have h9 := trig_dbl (10647/65536) (9868323197563/10000000000000) (2467080803741/2500000000000) (4043665599737/25000000000000) (8087331204699/50000000000000) (2434595068289/2500000000000) (48691901537499/50000000000000) (1184595068289/1250000000000) (23691901537499/25000000000000) (31923359232857/100000000000000) (15961679654887/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/65536) = (10647/32768) by norm_num] at h9
  have h10 := trig_dbl (10647/32768) (1184595068289/1250000000000) (23691901537499/25000000000000) (31923359232857/100000000000000) (15961679654887/50000000000000) (17961798090427/20000000000000) (11226123969251/12500000000000) (7961798090427/10000000000000) (4976123969251/6250000000000) (1890812695523/3125000000000) (6050600684107/10000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/32768) = (10647/16384) by norm_num] at h10
  have h11 := trig_dbl (10647/16384) (7961798090427/10000000000000) (4976123969251/6250000000000) (1890812695523/3125000000000) (6050600684107/10000000000000) (63390228832727/100000000000000) (15847558244707/25000000000000) (13390228832727/50000000000000) (3347558244707/12500000000000) (1505426890857/1562500000000) (19269465019233/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/16384) = (10647/8192) by norm_num] at h11
  have h12 := trig_dbl (10647/8192) (13390228832727/50000000000000) (3347558244707/12500000000000) (1505426890857/1562500000000) (19269465019233/20000000000000) (7171929127711/100000000000000) (1792983392273/25000000000000) (-42828070872289/50000000000000) (-10707016607727/12500000000000) (1290112675809/2500000000000) (25802262598491/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/8192) = (10647/4096) by norm_num] at h12
  exact h12

theorem cs10_0_39 : ((-27922500335283/50000000000000) ≤ Real.cos (16875/4096) ∧ Real.cos (16875/4096) ≤ (-27922482318711/50000000000000)) ∧ ((-82953855496459/100000000000000) ≤ Real.sin (16875/4096) ∧ Real.sin (16875/4096) ≤ (-82953803307661/100000000000000)) := by
  have h0 := trig_base (16875/33554432) (19999997470773/20000000000000) (99999987353867/100000000000000) (12572854227/25000000000000) (5029141691/10000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (16875/33554432) (19999997470773/20000000000000) (99999987353867/100000000000000) (12572854227/25000000000000) (5029141691/10000000000000) (99999974707731/100000000000000) (12499996838467/12500000000000) (49999974707731/50000000000000) (6249996838467/6250000000000) (12572852637/12500000000000) (100582821101/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/33554432) = (16875/16777216) by norm_num] at h1
  have h2 := trig_dbl (16875/16777216) (49999974707731/50000000000000) (6249996838467/6250000000000) (12572852637/12500000000000) (100582821101/100000000000000) (99999898830949/100000000000000) (9999989883097/10000000000000) (49999898830949/50000000000000) (4999989883097/5000000000000) (201165540433/100000000000000) (50291385111/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/16777216) = (16875/8388608) by norm_num] at h2
  have h3 := trig_dbl (16875/8388608) (49999898830949/50000000000000) (4999989883097/5000000000000) (201165540433/100000000000000) (50291385111/25000000000000) (19999919064841/20000000000000) (9999959532429/10000000000000) (9999919064841/10000000000000) (4999959532429/5000000000000) (100582566699/25000000000000) (20116513341/5000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/8388608) = (16875/4194304) by norm_num] at h3
  have h4 := trig_dbl (16875/4194304) (9999919064841/10000000000000) (4999959532429/5000000000000) (100582566699/25000000000000) (20116513341/5000000000000) (9999838130337/10000000000000) (99998381303711/100000000000000) (4999838130337/5000000000000) (49998381303711/50000000000000) (804654021059/100000000000000) (804654021109/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/4194304) = (16875/2097152) by norm_num] at h4
  have h5 := trig_dbl (16875/2097152) (4999838130337/5000000000000) (49998381303711/50000000000000) (804654021059/100000000000000) (804654021109/100000000000000) (99993525318287/100000000000000) (24998381329913/25000000000000) (49993525318287/50000000000000) (12498381329913/12500000000000) (1609255942487/100000000000000) (1609255942599/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/2097152) = (16875/1048576) by norm_num] at h5
  have h6 := trig_dbl (16875/1048576) (49993525318287/50000000000000) (12498381329913/12500000000000) (1609255942487/100000000000000) (1609255942599/100000000000000) (12496762868751/12500000000000) (24993525738867/25000000000000) (6246762868751/6250000000000) (12493525738867/12500000000000) (3218095108173/100000000000000) (643619021697/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/1048576) = (16875/524288) by norm_num] at h6
  have h7 := trig_dbl (16875/524288) (6246762868751/6250000000000) (12493525738867/12500000000000) (3218095108173/100000000000000) (643619021697/20000000000000) (99896438626319/100000000000000) (99896438648149/100000000000000) (49896438626319/50000000000000) (49896438648149/50000000000000) (128657132991/2000000000000) (6432856650877/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/524288) = (16875/262144) by norm_num] at h7
  have h8 := trig_dbl (16875/262144) (49896438626319/50000000000000) (49896438648149/50000000000000) (128657132991/2000000000000) (6432856650877/100000000000000) (248965458759/250000000000) (4979309179537/5000000000000) (123965458759/125000000000) (2479309179537/2500000000000) (12839065480247/100000000000000) (12839065488513/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/262144) = (16875/131072) by norm_num] at h8
  have h9 := trig_dbl (16875/131072) (123965458759/125000000000) (2479309179537/2500000000000) (12839065480247/100000000000000) (12839065488513/100000000000000) (98351583778107/100000000000000) (98351584123783/100000000000000) (48351583778107/50000000000000) (48351584123783/50000000000000) (2546561027673/10000000000000) (12732805168939/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/131072) = (16875/65536) by norm_num] at h9
  have h10 := trig_dbl (16875/65536) (48351583778107/50000000000000) (48351584123783/50000000000000) (2546561027673/10000000000000) (12732805168939/50000000000000) (93515026154051/100000000000000) (93515027491171/100000000000000) (43515026154051/50000000000000) (43515027491171/50000000000000) (49252103550237/100000000000000) (6156513002577/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/65536) = (16875/32768) by norm_num] at h10
  have h11 := trig_dbl (16875/32768) (43515026154051/50000000000000) (43515027491171/50000000000000) (49252103550237/100000000000000) (6156513002577/12500000000000) (75742300047509/100000000000000) (15148460940459/20000000000000) (25742300047509/50000000000000) (5148460940459/10000000000000) (85728262965223/100000000000000) (17145653283641/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/32768) = (16875/16384) by norm_num] at h11
  have h12 := trig_dbl (16875/16384) (25742300047509/50000000000000) (5148460940459/10000000000000) (85728262965223/100000000000000) (17145653283641/20000000000000) (26506640469439/100000000000000) (3313331256929/12500000000000) (-23493359530561/50000000000000) (-2936668743071/6250000000000) (882737067121/1000000000000) (88273726229479/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/16384) = (16875/8192) by norm_num] at h12
  have h13 := trig_dbl (16875/8192) (-23493359530561/50000000000000) (-2936668743071/6250000000000) (882737067121/1000000000000) (88273726229479/100000000000000) (22077499664717/100000000000000) (22077517681289/100000000000000) (-27922500335283/50000000000000) (-27922482318711/50000000000000) (-82953855496459/100000000000000) (-82953803307661/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/8192) = (16875/4096) by norm_num] at h13
  exact h13

theorem rcc10_0_b0 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (0) ≤ s.im) (h4 : s.im ≤ (1/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (5/8) (0) (1/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (0) (1/4) (355/4096) (355/4096) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (355/4096) _ _ _ _ (355/4096) cs10_0_0.1 cs10_0_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (124549/125000) (10459/125000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (-124549/250000) (-352729/1000000) (31377/1000000) (145467/500000) (-539504636213/1000000000000) (-31556251/1000000000000) (-190754850683/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (0) (1/4) (281/2048) (137446041/1000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (281/2048) _ _ _ _ (137446041/1000000000) cs10_0_1.1 cs10_0_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (124549/125000) (10459/125000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (170714297743/62500000000) (1403234918403/500000000000) (-234782760417/1000000000000) (-103092833333/1000000000000) (2330334377783/1000000000000) (-32191413249/500000000000) (1140380635663/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (124549/125000) (10459/125000) (260674934297/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (1/4) (577350271/1000000000) (260674934297/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b1 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (1/4) ≤ s.im) (h4 : s.im ≤ (1/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (5/8) (1/4) (1/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (1/4) (1/2) (1065/4096) (1734459411/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1065/4096) _ _ _ _ (1734459411/20000000000) cs10_0_2.1 cs10_0_2.2 hx2.1 hx2.2
  have t2 := tproj_lb (48439/50000) (123757/500000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (-845023/2000000) (-479071/2000000) (1340051/4000000) (608147/1000000) (-556189089/1250000000) (1141502467/20000000000) (-274269855109/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (1/4) (1/2) (1687/4096) (1099527281/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (1687/4096) _ _ _ _ (1099527281/8000000000) cs10_0_3.1 cs10_0_3.2 hx3.1 hx3.2
  have t3 := tproj_lb (48439/50000) (123757/500000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (1340814486111/500000000000) (2779442602431/1000000000000) (-143248623481/250000000000) (-431666986111/1000000000000) (1044407072279/500000000000) (-154066813799/500000000000) (224039827627/250000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (48439/50000) (123757/500000) (199377955399/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (1/2) (577350271/1000000000) (199377955399/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b2 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (0) ≤ s.im) (h4 : s.im ≤ (1/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (5/8) (3/4) (0) (1/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (0) (1/2) (355/2048) (355/2048) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (355/2048) _ _ _ _ (355/2048) cs10_0_4.1 cs10_0_4.2 hx2.1 hx2.2
  have t2 := tproj_lb (987127/1000000) (159307/1000000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (-2961381/8000000) (-668513/4000000) (159307/4000000) (4426429/8000000) (-428790967981/1000000000000) (-479573359/1000000000000) (-278347509547/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (0) (1/2) (1125/4096) (1125/4096) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (1125/4096) _ _ _ _ (1125/4096) cs10_0_5.1 cs10_0_5.2 hx3.1 hx3.2
  have t3 := tproj_lb (987127/1000000) (159307/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (552602606163/200000000000) (2873781887153/1000000000000) (-228588950521/500000000000) (-192270685329/1000000000000) (190056545123/100000000000) (-62390630487/250000000000) (362140340393/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (987127/1000000) (159307/1000000) (75760546239/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (5/8) (3/4) (1/2) (125816971/250000000) (75760546239/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b3 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (1/2) ≤ s.im) (h4 : s.im ≤ (3/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (5/8) (1/2) (3/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (1/2) (3/4) (887/2048) (1735098337/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (887/2048) _ _ _ _ (1735098337/20000000000) cs10_0_6.1 cs10_0_6.2 hx2.1 hx2.2
  have t2 := tproj_lb (915821/1000000) (401337/1000000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (-128621/500000) (-339441/8000000) (973459/1600000) (3550137/4000000) (-255807029141/1000000000000) (202562601417/1000000000000) (-37649496001/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (1/2) (3/4) (703/1024) (549743117/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (703/1024) _ _ _ _ (549743117/4000000000) cs10_0_7.1 cs10_0_7.2 hx3.1 hx3.2
  have t3 := tproj_lb (915821/1000000) (401337/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (2598172428819/1000000000000) (1358007995009/500000000000) (-894405128907/1000000000000) (-746416020833/1000000000000) (1652485747627/1000000000000) (-137968759557/200000000000) (242233387129/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (915821/1000000) (401337/1000000) (189575278257/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (3/4) (577350271/1000000000) (189575278257/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b4 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (3/4) ≤ s.im) (h4 : s.im ≤ (1)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (5/8) (3/4) (1) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (3/4) (1) (621/1024) (867018683/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (621/1024) _ _ _ _ (867018683/10000000000) cs10_0_8.1 cs10_0_8.2 hx2.1 hx2.2
  have t2 := tproj_lb (841583/1000000) (539941/1000000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (-63343/4000000) (1794779/8000000) (6669321/8000000) (2223107/2000000) (-7192447859/500000000000) (402867323977/1000000000000) (251899689111/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (3/4) (1) (3937/4096) (1099445187/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (3937/4096) _ _ _ _ (1099445187/8000000000) cs10_0_9.1 cs10_0_9.2 hx3.1 hx3.2
  have t3 := tproj_lb (841583/1000000) (539941/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (497521898611/200000000000) (1311021743707/500000000000) (-119103861849/100000000000) (-519726986111/500000000000) (541205410791/500000000000) (-1140180488439/1000000000000) (-2084583301/62500000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (841583/1000000) (539941/1000000) (40542121259/200000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (1) (577350271/1000000000) (40542121259/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b5 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (1/2) ≤ s.im) (h4 : s.im ≤ (3/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (5/8) (3/4) (1/2) (3/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (1/2) (3/4) (887/2048) (1735098337/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (887/2048) _ _ _ _ (1735098337/20000000000) cs10_0_6.1 cs10_0_6.2 hx2.1 hx2.2
  have t2 := tproj_lb (922721/1000000) (385207/1000000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (-245467/1600000) (2329/40000) (2230649/4000000) (6691947/8000000) (-19070133869/125000000000) (4641654803/25000000000) (1230276423/62500000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (1/2) (3/4) (703/1024) (549743117/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (703/1024) _ _ _ _ (549743117/4000000000) cs10_0_7.1 cs10_0_7.2 hx3.1 hx3.2
  have t3 := tproj_lb (922721/1000000) (385207/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (2672367273003/1000000000000) (2790074449653/1000000000000) (-86890464757/100000000000) (-44952244873/62500000000) (169967504161/100000000000) (-335087793339/500000000000) (90326498259/200000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (922721/1000000) (385207/1000000) (317900039063/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (5/8) (3/4) (3/4) (125816971/250000000) (317900039063/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b6 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (3/4) ≤ s.im) (h4 : s.im ≤ (1)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (5/8) (3/4) (3/4) (1) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (3/4) (1) (621/1024) (867018683/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (621/1024) _ _ _ _ (867018683/10000000000) cs10_0_8.1 cs10_0_8.2 hx2.1 hx2.2
  have t2 := tproj_lb (213537/250000) (129959/250000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (139143/2000000) (306299/1000000) (77057/100000) (2098173/2000000) (51133474547/1000000000000) (186188353409/500000000000) (251820659841/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (3/4) (1) (3937/4096) (1099445187/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (3937/4096) _ _ _ _ (1099445187/8000000000) cs10_0_9.1 cs10_0_9.2 hx3.1 hx3.2
  have t3 := tproj_lb (213537/250000) (129959/250000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (1285325018229/500000000000) (541003738889/200000000000) (-579472197917/500000000000) (-502638672743/500000000000) (223708699113/200000000000) (-1109456710137/1000000000000) (3986294039/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (213537/250000) (129959/250000) (8134461347/25000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (5/8) (3/4) (1) (125816971/250000000) (8134461347/25000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b7 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (1)) (h3 : (0) ≤ s.im) (h4 : s.im ≤ (1/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (3/4) (1) (0) (1/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (0) (1/2) (355/2048) (355/2048) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (355/2048) _ _ _ _ (355/2048) cs10_0_4.1 cs10_0_4.2 hx2.1 hx2.2
  have t2 := tproj_lb (988657/1000000) (1869/12500) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (594603559/1000000000) _ _ _ _ (-988657/4000000) (1869/25000) (0) (1063417/2000000) (-143151857877/500000000000) (-115213971/250000000000) (-42627808723/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 64 (83333333/250000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (0) (1/2) (1125/4096) (1125/4096) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (1125/4096) _ _ _ _ (1125/4096) cs10_0_5.1 cs10_0_5.2 hx3.1 hx3.2
  have t3 := tproj_lb (988657/1000000) (1869/12500) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (438691339/1000000000) _ _ _ _ (141518697309/50000000000) (3005427666667/1000000000000) (-5607/12500) (-41789329861/250000000000) (1946900313599/1000000000000) (-30607276891/125000000000) (567347363887/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (988657/1000000) (1869/12500) (29934375799/200000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (3/4) (1) (1/2) (438691339/1000000000) (29934375799/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b8 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (1)) (h3 : (1/2) ≤ s.im) (h4 : s.im ≤ (1)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (3/4) (1) (1/2) (1) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (1/2) (1) (2129/4096) (6934871607/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (2129/4096) _ _ _ _ (6934871607/40000000000) cs10_0_10.1 cs10_0_10.2 hx2.1 hx2.2
  have t2 := tproj_lb (112903/125000) (85787/200000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (594603559/1000000000) _ _ _ _ (-22677/2000000) (85787/200000) (112903/250000) (4041831/4000000) (-5903404521/500000000000) (73006108477/500000000000) (67102703821/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 64 (83333333/250000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (1/2) (1) (3375/4096) (10986738609/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (3375/4096) _ _ _ _ (10986738609/40000000000) cs10_0_11.1 cs10_0_11.2 hx3.1 hx3.2
  have t3 := tproj_lb (112903/125000) (85787/200000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (438691339/1000000000) _ _ _ _ (535437523611/200000000000) (2929781972223/1000000000000) (-525873947917/500000000000) (-47509611/64000000) (1083300673381/1000000000000) (-33147152191/31250000000) (7530601059/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (112903/125000) (85787/200000) (791185061/12500000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (3/4) (1) (1) (438691339/1000000000) (791185061/12500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b9 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (1) ≤ s.im) (h4 : s.im ≤ (5/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (5/8) (1) (5/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (1) (5/4) (1597/2048) (346595279/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1597/2048) _ _ _ _ (346595279/4000000000) cs10_0_12.1 cs10_0_12.2 hx2.1 hx2.2
  have t2 := tproj_lb (187801/250000) (329959/500000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (71079/250000) (135799/250000) (3994693/4000000) (317241/250000) (17753139027/100000000000) (153914981237/250000000000) (257160467469/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (1) (5/4) (2531/2048) (54970207/400000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (2531/2048) _ _ _ _ (54970207/400000000) cs10_0_13.1 cs10_0_13.2 hx3.1 hx3.2
  have t3 := tproj_lb (187801/250000) (329959/500000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (2357948965277/1000000000000) (1252590513021/500000000000) (-1457789978299/1000000000000) (-8355367/6400000) (56385193071/125000000000) (-1577110306981/1000000000000) (-650113011133/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (187801/250000) (329959/500000) (29704784761/200000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (5/4) (577350271/1000000000) (29704784761/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b10 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (5/4) ≤ s.im) (h4 : s.im ≤ (3/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (5/8) (5/4) (3/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (5/4) (3/2) (61/64) (693528197/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (61/64) _ _ _ _ (693528197/8000000000) cs10_0_14.1 cs10_0_14.2 hx2.1 hx2.2
  have t2 := tproj_lb (325051/500000) (379857/500000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (1249183/2000000) (3583131/4000000) (4390081/4000000) (135501/100000) (38447294313/125000000000) (799585471089/1000000000000) (358953459893/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (5/4) (3/2) (6187/4096) (1099363093/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (6187/4096) _ _ _ _ (1099363093/8000000000) cs10_0_15.1 cs10_0_15.2 hx3.1 hx3.2
  have t3 := tproj_lb (325051/500000) (379857/500000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (2217455777777/1000000000000) (1186831197483/500000000000) (-423115530599/250000000000) (-4934743/3200000) (-36629753713/200000000000) (-960982549933/500000000000) (-48615522497/40000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (325051/500000) (379857/500000) (127110357361/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (3/2) (577350271/1000000000) (127110357361/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b11 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (1) ≤ s.im) (h4 : s.im ≤ (5/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (5/8) (3/4) (1) (5/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (1) (5/4) (1597/2048) (346595279/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1597/2048) _ _ _ _ (346595279/4000000000) cs10_0_12.1 cs10_0_12.2 hx2.1 hx2.2
  have t2 := tproj_lb (77013/100000) (63773/100000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (55829/160000) (60463/100000) (14873/16000) (961449/800000) (217878170491/1000000000000) (7163183491/12500000000) (470291485031/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (1) (5/4) (2531/2048) (54970207/400000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (2531/2048) _ _ _ _ (54970207/400000000) cs10_0_13.1 cs10_0_13.2 hx3.1 hx3.2
  have t3 := tproj_lb (77013/100000) (63773/100000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (1225422328559/500000000000) (2598373107639/1000000000000) (-711012196181/500000000000) (-633541460503/500000000000) (234426361577/500000000000) (-1538417302463/1000000000000) (-538277502631/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (77013/100000) (63773/100000) (702363081/2500000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (5/8) (3/4) (5/4) (125816971/250000000) (702363081/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b12 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (5/4) ≤ s.im) (h4 : s.im ≤ (3/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (5/8) (3/4) (5/4) (3/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (5/4) (3/2) (61/64) (693528197/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (61/64) _ _ _ _ (693528197/8000000000) cs10_0_14.1 cs10_0_14.2 hx2.1 hx2.2
  have t2 := tproj_lb (135091/200000) (147453/200000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (1069257/1600000) (749627/800000) (205727/200000) (2063451/1600000) (329095405359/1000000000000) (149879986461/200000000000) (80159645363/125000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (5/4) (3/2) (6187/4096) (1099363093/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (6187/4096) _ _ _ _ (1099363093/8000000000) cs10_0_15.1 cs10_0_15.2 hx3.1 hx3.2
  have t3 := tproj_lb (135091/200000) (147453/200000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (1160147125651/500000000000) (495481388889/200000000000) (-827887452257/500000000000) (-1502015618489/1000000000000) (-191153565929/1000000000000) (-1880302984391/1000000000000) (-521248777439/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (135091/200000) (147453/200000) (133532616513/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (5/8) (3/4) (3/2) (125816971/250000000) (133532616513/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b13 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (3/2) ≤ s.im) (h4 : s.im ≤ (7/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (5/8) (3/2) (7/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (3/2) (7/4) (2307/2048) (867440733/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (2307/2048) _ _ _ _ (867440733/10000000000) cs10_0_16.1 cs10_0_16.2 hx2.1 hx2.2
  have t2 := tproj_lb (543361/1000000) (839379/1000000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (246847/250000) (10121223/8000000) (9038469/8000000) (1096457/800000) (84695738589/250000000000) (230524497393/250000000000) (102197517403/125000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (3/2) (7/4) (457/256) (549661023/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (457/256) _ _ _ _ (549661023/4000000000) cs10_0_17.1 cs10_0_17.2 hx3.1 hx3.2
  have t3 := tproj_lb (543361/1000000) (839379/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (2073780241319/1000000000000) (558840663737/250000000000) (-1895306792969/1000000000000) (-109313343967/62500000000) (-782684151747/1000000000000) (-105618628159/50000000000) (-417865444731/250000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (543361/1000000) (839379/1000000) (1335063603/10000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (7/4) (577350271/1000000000) (1335063603/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b14 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (7/4) ≤ s.im) (h4 : s.im ≤ (2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (5/8) (7/4) (2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (7/4) (2) (5323/4096) (3469352589/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (5323/4096) _ _ _ _ (3469352589/40000000000) cs10_0_18.1 cs10_0_18.2 hx2.1 hx2.2
  have t2 := tproj_lb (435339/1000000) (180031/200000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (5430407/4000000) (13096463/8000000) (8795211/8000000) (2641511/2000000) (61495408217/250000000000) (963852541571/1000000000000) (392240202193/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (7/4) (2) (8437/4096) (1099280999/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (8437/4096) _ _ _ _ (1099280999/8000000000) cs10_0_19.1 cs10_0_19.2 hx3.1 hx3.2
  have t3 := tproj_lb (435339/1000000) (180031/200000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (30934779/16000000) (1048589902561/500000000000) (-1034164121311/500000000000) (-481943144097/250000000000) (-254668738883/200000000000) (-2110118157181/1000000000000) (-976721308469/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (435339/1000000) (180031/200000) (23579942181/125000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (2) (577350271/1000000000) (23579942181/125000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b15 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (3/2) ≤ s.im) (h4 : s.im ≤ (7/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (5/8) (3/4) (3/2) (7/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (3/2) (7/4) (2307/2048) (867440733/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (2307/2048) _ _ _ _ (867440733/10000000000) cs10_0_16.1 cs10_0_16.2 hx2.1 hx2.2
  have t2 := tproj_lb (143679/250000) (81823/100000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (2023653/2000000) (2576447/2000000) (2133263/2000000) (5250357/4000000) (86792013617/250000000000) (87053571729/100000000000) (724050992841/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (3/2) (7/4) (457/256) (549661023/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (457/256) _ _ _ _ (549661023/4000000000) cs10_0_17.1 cs10_0_17.2 hx3.1 hx3.2
  have t3 := tproj_lb (143679/250000) (81823/100000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (546488016927/250000000000) (2349234222223/1000000000000) (-1859986635417/1000000000000) (-213686649197/125000000000) (-82255485051/100000000000) (-64781476789/31250000000) (-728621707481/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (143679/250000) (81823/100000) (278634077879/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (5/8) (3/4) (7/4) (125816971/250000000) (278634077879/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b16 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (7/4) ≤ s.im) (h4 : s.im ≤ (2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (5/8) (3/4) (7/4) (2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (7/4) (2) (5323/4096) (3469352589/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (5323/4096) _ _ _ _ (3469352589/40000000000) cs10_0_18.1 cs10_0_18.2 hx2.1 hx2.2
  have t2 := tproj_lb (471951/1000000) (881511/1000000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (10925301/8000000) (6580137/4000000) (261573/250000) (10195749/8000000) (247442169579/1000000000000) (917291197153/1000000000000) (13851092033/20000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (7/4) (2) (8437/4096) (1099280999/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (8437/4096) _ _ _ _ (1099280999/8000000000) cs10_0_19.1 cs10_0_19.2 hx3.1 hx3.2
  have t3 := tproj_lb (471951/1000000) (881511/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (410777104427/200000000000) (2220249854167/1000000000000) (-2036070630209/1000000000000) (-1890504266927/1000000000000) (-21063563739/15625000000) (-519302197491/250000000000) (-1723831842107/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (471951/1000000) (881511/1000000) (334385384543/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (5/8) (3/4) (2) (125816971/250000000) (334385384543/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b17 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (7/8)) (h3 : (1) ≤ s.im) (h4 : s.im ≤ (5/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (3/4) (7/8) (1) (5/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (1) (5/4) (1597/2048) (346595279/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1597/2048) _ _ _ _ (346595279/4000000000) cs10_0_12.1 cs10_0_12.2 hx2.1 hx2.2
  have t2 := tproj_lb (196813/250000) (154117/250000) 2 (s.re - 1) s.im s.re s.im (109050773/200000000) (594603559/1000000000) _ _ _ _ (83931/200000) (1344357/2000000) (1728621/2000000) (569091/500000) (262039194361/1000000000000) (266414133733/500000000000) (433404555723/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (1) (5/4) (2531/2048) (54970207/400000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (2531/2048) _ _ _ _ (54970207/400000000) cs10_0_13.1 cs10_0_13.2 hx3.1 hx3.2
  have t3 := tproj_lb (196813/250000) (154117/250000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (76480179/200000000) (438691339/1000000000) _ _ _ _ (2541876361111/1000000000000) (2689639168403/1000000000000) (-1387317633681/1000000000000) (-307461112847/250000000000) (97253463239/200000000000) (-1500869790371/1000000000000) (-445097317949/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (196813/250000) (154117/250000) (203981118887/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (3/4) (7/8) (5/4) (438691339/1000000000) (203981118887/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b18 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (7/8)) (h3 : (5/4) ≤ s.im) (h4 : s.im ≤ (3/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (3/4) (7/8) (5/4) (3/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (5/4) (3/2) (61/64) (693528197/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (61/64) _ _ _ _ (693528197/8000000000) cs10_0_14.1 cs10_0_14.2 hx2.1 hx2.2
  have t2 := tproj_lb (698571/1000000) (3577/5000) 2 (s.re - 1) s.im s.re s.im (109050773/200000000) (594603559/1000000000) _ _ _ _ (2878429/4000000) (7886229/8000000) (770111/800000) (2453413/2000000) (177184298733/500000000000) (43832446281/62500000000) (143904454839/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (5/4) (3/2) (6187/4096) (1099363093/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (6187/4096) _ _ _ _ (1099363093/8000000000) cs10_0_15.1 cs10_0_15.2 hx3.1 hx3.2
  have t3 := tproj_lb (698571/1000000) (3577/5000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (76480179/200000000) (438691339/1000000000) _ _ _ _ (2420637685763/1000000000000) (1289258123047/500000000000) (-1619528784723/1000000000000) (-1462577864583/1000000000000) (-99477515463/500000000000) (-45978544531/25000000000) (-894095419541/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (698571/1000000) (3577/5000) (80225929963/200000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (3/4) (7/8) (3/2) (438691339/1000000000) (80225929963/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b19 (s : ℂ) (h1 : (7/8) ≤ s.re) (h2 : s.re ≤ (1)) (h3 : (1) ≤ s.im) (h4 : s.im ≤ (3/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (7/8) (1) (1) (3/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (1) (3/2) (3549/4096) (6932315913/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (3549/4096) _ _ _ _ (6932315913/40000000000) cs10_0_20.1 cs10_0_20.2 hx2.1 hx2.2
  have t2 := tproj_lb (381137/500000) (647099/1000000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (136313467/250000000) _ _ _ _ (2207259/4000000) (1941297/2000000) (381137/500000) (9794387/8000000) (130841905811/500000000000) (224386925269/500000000000) (355228830369/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (1) (3/2) (5625/4096) (10987149093/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (5625/4096) _ _ _ _ (10987149093/40000000000) cs10_0_21.1 cs10_0_21.2 hx3.1 hx3.2
  have t3 := tproj_lb (381137/500000) (647099/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (191200449/500000000) _ _ _ _ (1263126271267/500000000000) (694483607639/250000000000) (-305260863889/200000000000) (-627488347873/500000000000) (-217943001827/1000000000000) (-239484376181/125000000000) (-815973923681/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (381137/500000) (647099/1000000) (5691853543/62500000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (7/8) (1) (3/2) (191200449/500000000) (5691853543/62500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b20 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (7/8)) (h3 : (3/2) ≤ s.im) (h4 : s.im ≤ (7/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (3/4) (7/8) (3/2) (7/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (3/2) (7/4) (2307/2048) (867440733/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (2307/2048) _ _ _ _ (867440733/10000000000) cs10_0_16.1 cs10_0_16.2 hx2.1 hx2.2
  have t2 := tproj_lb (603537/1000000) (797209/1000000) 2 (s.re - 1) s.im s.re s.im (109050773/200000000) (594603559/1000000000) _ _ _ _ (4179717/4000000) (10557389/8000000) (8039653/8000000) (313873/250000) (17926297383/50000000000) (102524939071/125000000000) (642704612963/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (3/2) (7/4) (457/256) (549661023/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (457/256) _ _ _ _ (549661023/4000000000) cs10_0_17.1 cs10_0_17.2 hx3.1 hx3.2
  have t3 := tproj_lb (603537/1000000) (797209/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (76480179/200000000) (438691339/1000000000) _ _ _ _ (1147599083333/500000000000) (1229978999349/500000000000) (-912163680773/500000000000) (-166990678993/100000000000) (-215330847467/250000000000) (-203326399667/100000000000) (-1269830416453/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (603537/1000000) (797209/1000000) (41780344651/100000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (3/4) (7/8) (7/4) (438691339/1000000000) (41780344651/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b21 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (7/8)) (h3 : (7/4) ≤ s.im) (h4 : s.im ≤ (2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (3/4) (7/8) (7/4) (2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (7/4) (2) (5323/4096) (3469352589/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (5323/4096) _ _ _ _ (3469352589/40000000000) cs10_0_18.1 cs10_0_18.2 hx2.1 hx2.2
  have t2 := tproj_lb (505873/1000000) (862491/1000000) 2 (s.re - 1) s.im s.re s.im (109050773/200000000) (594603559/1000000000) _ _ _ _ (1382891/1000000) (13293983/8000000) (7944713/8000000) (196379/160000) (250563750569/1000000000000) (870647880659/1000000000000) (61134497541/100000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (7/4) (2) (8437/4096) (1099280999/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (8437/4096) _ _ _ _ (1099280999/8000000000) cs10_0_19.1 cs10_0_19.2 hx3.1 hx3.2
  have t3 := tproj_lb (505873/1000000) (862491/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (76480179/200000000) (438691339/1000000000) _ _ _ _ (2171184956597/1000000000000) (2339858786893/1000000000000) (-1001320433811/500000000000) (-118552711/64000000) (-1420690979779/1000000000000) (-2043103589653/1000000000000) (-759768338843/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (505873/1000000) (862491/1000000) (118674824431/250000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (3/4) (7/8) (2) (438691339/1000000000) (118674824431/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b22 (s : ℂ) (h1 : (7/8) ≤ s.re) (h2 : s.re ≤ (1)) (h3 : (3/2) ≤ s.im) (h4 : s.im ≤ (2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (7/8) (1) (3/2) (2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (3/2) (2) (621/512) (867018683/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (621/512) _ _ _ _ (867018683/5000000000) cs10_0_22.1 cs10_0_22.2 hx2.1 hx2.2
  have t2 := tproj_lb (583867/1000000) (32469/40000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (136313467/250000000) _ _ _ _ (9156833/8000000) (32469/20000) (1751601/2000000) (10153597/8000000) (12655718769/62500000000) (334218074737/500000000000) (217731912009/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (3/2) (2) (7875/4096) (10987559577/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (7875/4096) _ _ _ _ (10987559577/40000000000) cs10_0_23.1 cs10_0_23.2 hx3.1 hx3.2
  have t3 := tproj_lb (583867/1000000) (32469/40000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (191200449/500000000) _ _ _ _ (2282621456163/1000000000000) (1285965072917/500000000000) (-2468219/1280000) (-418870071723/250000000000) (-1592764665423/1000000000000) (-584967506307/250000000000) (-1503843037211/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (583867/1000000) (32469/40000) (76224911807/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (7/8) (1) (2) (191200449/500000000) (76224911807/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b23 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (2) ≤ s.im) (h4 : s.im ≤ (9/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (5/8) (2) (9/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (2) (9/4) (6033/4096) (3467230647/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (6033/4096) _ _ _ _ (3467230647/40000000000) cs10_0_24.1 cs10_0_24.2 hx2.1 hx2.2
  have t2 := tproj_lb (329509/1000000) (472023/500000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (137867/80000) (16004301/8000000) (4052141/4000000) (4853673/4000000) (3811604087/200000000000) (115046766211/125000000000) (609146384349/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (2) (9/4) (4781/2048) (68702497/500000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (4781/2048) _ _ _ _ (68702497/500000000) cs10_0_25.1 cs10_0_25.2 hx3.1 hx3.2
  have t3 := tproj_lb (329509/1000000) (472023/500000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (180157028993/100000000000) (982394589627/500000000000) (-553645060547/250000000000) (-133181949/64000000) (-814391950367/500000000000) (-475970586673/250000000000) (-254948226913/125000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (329509/1000000) (472023/500000) (58579613809/200000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (9/4) (577350271/1000000000) (58579613809/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b24 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (9/4) ≤ s.im) (h4 : s.im ≤ (5/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (5/8) (9/4) (5/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (9/4) (5/2) (6743/4096) (866590787/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (6743/4096) _ _ _ _ (866590787/10000000000) cs10_0_26.1 cs10_0_26.2 hx2.1 hx2.2
  have t2 := tproj_lb (228453/1000000) (243363/250000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (4152081/2000000) (18783681/8000000) (703251/800000) (2115717/2000000) (-47555458221/125000000000) (8003842823/10000000000) (34037225063/125000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (9/4) (5/2) (10687/4096) (219839781/1600000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (10687/4096) _ _ _ _ (219839781/1600000000) cs10_0_27.1 cs10_0_27.2 hx3.1 hx3.2
  have t3 := tproj_lb (228453/1000000) (243363/250000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (841065395833/500000000000) (184262574349/100000000000) (-149606071/64000000) (-276462298177/125000000000) (-184070920613/100000000000) (-301575821037/200000000000) (-966654184503/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (228453/1000000) (243363/250000) (207514965749/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (5/2) (577350271/1000000000) (207514965749/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b25 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (2) ≤ s.im) (h4 : s.im ≤ (9/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (5/8) (3/4) (2) (9/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (2) (9/4) (6033/4096) (3467230647/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (6033/4096) _ _ _ _ (3467230647/40000000000) cs10_0_24.1 cs10_0_24.2 hx2.1 hx2.2
  have t2 := tproj_lb (370463/1000000) (928739/1000000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (2749687/1600000) (1997047/1000000) (3892443/4000000) (9454551/8000000) (237564061/12500000000) (442050737929/500000000000) (107398079249/200000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (2) (9/4) (4781/2048) (68702497/500000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (4781/2048) _ _ _ _ (68702497/500000000) cs10_0_25.1 cs10_0_25.2 hx3.1 hx3.2
  have t3 := tproj_lb (370463/1000000) (928739/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (1929057112413/1000000000000) (2095843543403/1000000000000) (-1093242950521/500000000000) (-204708019401/100000000000) (-1737426212439/1000000000000) (-234966192971/125000000000) (-72815932941/40000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (370463/1000000) (928739/1000000) (10878661193/25000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (5/8) (3/4) (9/4) (125816971/250000000) (10878661193/25000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b26 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (9/4) ≤ s.im) (h4 : s.im ≤ (5/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (5/8) (3/4) (9/4) (5/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (9/4) (5/2) (6743/4096) (866590787/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (6743/4096) _ _ _ _ (866590787/10000000000) cs10_0_26.1 cs10_0_26.2 hx2.1 hx2.2
  have t2 := tproj_lb (68197/250000) (961969/1000000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (8248539/4000000) (4673451/2000000) (3417061/4000000) (8341667/8000000) (-378623301839/1000000000000) (777805340073/1000000000000) (9494202377/40000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (9/4) (5/2) (10687/4096) (219839781/1600000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (10687/4096) _ _ _ _ (219839781/1600000000) cs10_0_27.1 cs10_0_27.2 hx3.1 hx3.2
  have t3 := tproj_lb (68197/250000) (961969/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (363065429861/200000000000) (247543358507/125000000000) (-2314224916667/1000000000000) (-2181809680989/1000000000000) (-989143542643/500000000000) (-298560837653/200000000000) (-1746888760411/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (68197/250000) (961969/1000000) (276300524507/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (5/8) (3/4) (5/2) (125816971/250000000) (276300524507/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b27 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (5/2) ≤ s.im) (h4 : s.im ≤ (11/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (5/8) (5/2) (11/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (5/2) (11/4) (7453/4096) (693697019/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (7453/4096) _ _ _ _ (693697019/8000000000) cs10_0_28.1 cs10_0_28.2 hx2.1 hx2.2
  have t2 := tproj_lb (2093/15625) (495443/500000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (2410239/1000000) (5349409/2000000) (2825849/4000000) (863811/1000000) (-890509761821/1000000000000) (311726593113/500000000000) (-11802344753/62500000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (5/2) (11/4) (2953/1024) (549578929/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (2953/1024) _ _ _ _ (549578929/4000000000) cs10_0_29.1 cs10_0_29.2 hx3.1 hx3.2
  have t3 := tproj_lb (2093/15625) (495443/500000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (315581211111/200000000000) (55488121/32000000) (-2440946974827/1000000000000) (-2323158364583/1000000000000) (-957470997739/500000000000) (-957710791483/1000000000000) (-1658526865041/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (2093/15625) (495443/500000) (562874618911/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (11/4) (577350271/1000000000) (562874618911/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b28 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (11/4) ≤ s.im) (h4 : s.im ≤ (3)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (5/8) (11/4) (3) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (11/4) (3) (8163/4096) (1735303521/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (8163/4096) _ _ _ _ (1735303521/20000000000) cs10_0_30.1 cs10_0_30.2 hx2.1 hx2.2
  have t2 := tproj_lb (47109/1000000) (998789/1000000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (10892461/4000000) (23829609/8000000) (806553/1600000) (1281443/2000000) (-739408809913/500000000000) (83221713503/200000000000) (-150289755849/200000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (11/4) (3) (12937/4096) (1099116811/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (12937/4096) _ _ _ _ (1099116811/8000000000) cs10_0_31.1 cs10_0_31.2 hx3.1 hx3.2
  have t3 := tproj_lb (47109/1000000) (998789/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (745390114583/500000000000) (164128280599/100000000000) (-2528001604601/1000000000000) (-2418391527777/1000000000000) (-373308975481/200000000000) (-304714809891/1000000000000) (-156697171109/125000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (47109/1000000) (998789/1000000) (718089101883/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (3) (577350271/1000000000) (718089101883/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b29 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (5/2) ≤ s.im) (h4 : s.im ≤ (3)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (5/8) (3/4) (5/2) (3) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (5/2) (3) (61/32) (693528197/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (61/32) _ _ _ _ (693528197/4000000000) cs10_0_32.1 cs10_0_32.2 hx2.1 hx2.2
  have t2 := tproj_lb (6861/50000) (990439/1000000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (7577/3125) (734253/250000) (2362639/4000000) (6264597/8000000) (-1476082937773/1000000000000) (11383177847/25000000000) (-330939132871/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (5/2) (3) (12375/4096) (2197676109/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (12375/4096) _ _ _ _ (2197676109/8000000000) cs10_0_33.1 cs10_0_33.2 hx3.1 hx3.2
  have t3 := tproj_lb (6861/50000) (990439/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (200747095269/125000000000) (30350347/16000000) (-1248247540799/500000000000) (-2320004266927/1000000000000) (-2404270882831/1000000000000) (-61596591943/62500000000) (-852992851793/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (6861/50000) (990439/1000000) (3548501917/62500000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (5/8) (3/4) (3) (125816971/250000000) (3548501917/62500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b30 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (7/8)) (h3 : (2) ≤ s.im) (h4 : s.im ≤ (5/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (3/4) (7/8) (2) (5/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (2) (5/2) (1597/1024) (346595279/2000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1597/1024) _ _ _ _ (346595279/2000000000) cs10_0_34.1 cs10_0_34.2 hx2.1 hx2.2
  have t2 := tproj_lb (361101/1000000) (932419/1000000) 2 (s.re - 1) s.im s.re s.im (109050773/200000000) (594603559/1000000000) _ _ _ _ (7098251/4000000) (18287279/8000000) (1342007/1600000) (4543429/4000000) (-370481930047/1000000000000) (346673655097/500000000000) (176043596399/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (2) (5/2) (10125/4096) (10987970061/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (10125/4096) _ _ _ _ (10987970061/40000000000) cs10_0_35.1 cs10_0_35.2 hx3.1 hx3.2
  have t3 := tproj_lb (361101/1000000) (932419/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (76480179/200000000) (438691339/1000000000) _ _ _ _ (1931913022569/1000000000000) (1116800999349/500000000000) (-226141424783/100000000000) (-6386832449/3125000000) (-118238692051/50000000000) (-2024928432293/1000000000000) (-481431092023/250000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (361101/1000000) (932419/1000000) (24881978307/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (3/4) (7/8) (5/2) (438691339/1000000000) (24881978307/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b31 (s : ℂ) (h1 : (7/8) ≤ s.re) (h2 : s.re ≤ (1)) (h3 : (2) ≤ s.im) (h4 : s.im ≤ (5/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (7/8) (1) (2) (5/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (2) (5/2) (1597/1024) (346595279/2000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1597/1024) _ _ _ _ (346595279/2000000000) cs10_0_34.1 cs10_0_34.2 hx2.1 hx2.2
  have t2 := tproj_lb (99659/250000) (917/1000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (136313467/250000000) _ _ _ _ (3568341/2000000) (917/400) (99659/125000) (222243/200000) (-371550004627/1000000000000) (41191021857/62500000000) (71876586127/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (2) (5/2) (10125/4096) (10987970061/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (10125/4096) _ _ _ _ (10987970061/40000000000) cs10_0_35.1 cs10_0_35.2 hx3.1 hx3.2
  have t3 := tproj_lb (99659/250000) (917/1000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (191200449/500000000) _ _ _ _ (2055782810763/1000000000000) (2361545666667/1000000000000) (-1116932638889/500000000000) (-12836621/6400000) (-500046241019/200000000000) (-62508136767/31250000000) (-1720992022261/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (99659/250000) (917/1000) (206931649993/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (7/8) (1) (5/2) (191200449/500000000) (206931649993/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b32 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (1)) (h3 : (5/2) ≤ s.im) (h4 : s.im ≤ (3)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (3/4) (1) (5/2) (3) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (5/2) (3) (61/32) (693528197/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (61/32) _ _ _ _ (693528197/4000000000) cs10_0_32.1 cs10_0_32.2 hx2.1 hx2.2
  have t2 := tproj_lb (102167/500000) (489399/500000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (594603559/1000000000) _ _ _ _ (4791823/2000000) (1468197/500000) (102167/200000) (1715403/2000000) (-1475772343449/1000000000000) (78758380343/200000000000) (-40209338839/62500000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 64 (83333333/250000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (5/2) (3) (12375/4096) (2197676109/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (12375/4096) _ _ _ _ (2197676109/8000000000) cs10_0_33.1 cs10_0_33.2 hx3.1 hx3.2
  have t3 := tproj_lb (102167/500000) (489399/500000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (438691339/1000000000) _ _ _ _ (1792796052083/1000000000000) (2127290847223/1000000000000) (-312993920139/125000000000) (-140044875651/62500000000) (-539257986689/200000000000) (-49424449941/50000000000) (-323296120743/200000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (102167/500000) (489399/500000) (136081474861/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (3/4) (1) (3) (438691339/1000000000) (136081474861/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b33 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (3) ≤ s.im) (h4 : s.im ≤ (7/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (3/4) (3) (7/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 48 (148650889/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (3) (7/2) (9227/4096) (6933183437/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (9227/4096) _ _ _ _ (6933183437/40000000000) cs10_0_36.1 cs10_0_36.2 hx2.1 hx2.2
  have t2 := tproj_lb (-10677/250000) (998987/1000000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (707106783/1000000000) _ _ _ _ (1503819/500000) (7035617/2000000) (16043/160000) (742739/2000000) (-2826877756683/1000000000000) (60467442077/1000000000000) (-97807374901/50000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 48 (54836417/125000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (3) (7/2) (14625/4096) (10988791029/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (14625/4096) _ _ _ _ (10988791029/40000000000) cs10_0_37.1 cs10_0_37.2 hx3.1 hx3.2
  have t3 := tproj_lb (-10677/250000) (998987/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (577350271/1000000000) _ _ _ _ (22185511/16000000) (1694171284723/1000000000000) (-1346976450521/500000000000) (-154025360243/62500000000) (-2006096930271/1000000000000) (86999064737/250000000000) (-478652435967/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (-10677/250000) (998987/1000000) (47092815023/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (3/4) (7/2) (577350271/1000000000) (47092815023/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b34 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (7/2) ≤ s.im) (h4 : s.im ≤ (4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (3/4) (7/2) (4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 48 (148650889/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (7/2) (4) (10647/4096) (6934004133/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (10647/4096) _ _ _ _ (6934004133/40000000000) cs10_0_38.1 cs10_0_38.2 hx2.1 hx2.2
  have t2 := tproj_lb (-167143/1000000) (985831/1000000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (707106783/1000000000) _ _ _ _ (13968777/4000000) (8053791/2000000) (-1688457/4000000) (-18417/200000) (-4147346068391/1000000000000) (-145501801677/500000000000) (-3138387158217/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 48 (54836417/125000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (7/2) (4) (16875/4096) (10989201513/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (16875/4096) _ _ _ _ (10989201513/40000000000) cs10_0_39.1 cs10_0_39.2 hx3.1 hx3.2
  have t3 := tproj_lb (-167143/1000000) (985831/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (577350271/1000000000) _ _ _ _ (1302413710069/1000000000000) (328446726389/200000000000) (-141862246441/50000000000) (-2558542340277/1000000000000) (-684138145297/500000000000) (56779989863/40000000000) (11235643169/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (-167143/1000000) (985831/1000000) (376278378121/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (3/4) (4) (577350271/1000000000) (376278378121/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b35 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (1)) (h3 : (3) ≤ s.im) (h4 : s.im ≤ (7/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (3/4) (1) (3) (7/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (3) (7/2) (9227/4096) (6933183437/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (9227/4096) _ _ _ _ (6933183437/40000000000) cs10_0_36.1 cs10_0_36.2 hx2.1 hx2.2
  have t2 := tproj_lb (52499/1000000) (24963/25000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (594603559/1000000000) _ _ _ _ (11929741/4000000) (174741/50000) (157497/1000000) (866753/2000000) (-140420220737/50000000000) (4748957539/50000000000) (-201676539879/125000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 64 (83333333/250000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (3) (7/2) (14625/4096) (10988791029/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (14625/4096) _ _ _ _ (10988791029/40000000000) cs10_0_37.1 cs10_0_37.2 hx3.1 hx3.2
  have t3 := tproj_lb (52499/1000000) (24963/25000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (438691339/1000000000) _ _ _ _ (418045487413/250000000000) (994430291667/500000000000) (-2664994041667/1000000000000) (-303599111111/125000000000) (-1177521761507/500000000000) (342967400693/1000000000000) (-882680368271/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (52499/1000000) (24963/25000) (486342562697/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (3/4) (1) (7/2) (438691339/1000000000) (486342562697/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

theorem rcc10_0_b36 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (1)) (h3 : (7/2) ≤ s.im) (h4 : s.im ≤ (4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (3/4) (1) (7/2) (4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (7/2) (4) (10647/4096) (6934004133/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (10647/4096) _ _ _ _ (6934004133/40000000000) cs10_0_38.1 cs10_0_38.2 hx2.1 hx2.2
  have t2 := tproj_lb (-71679/1000000) (997327/1000000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (594603559/1000000000) _ _ _ _ (6981289/2000000) (16028911/4000000) (-71679/250000) (-6179/4000000) (-2063545013039/500000000000) (-197660678689/1000000000000) (-2571512160843/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 64 (83333333/250000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (7/2) (4) (16875/4096) (10989201513/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (16875/4096) _ _ _ _ (10989201513/40000000000) cs10_0_39.1 cs10_0_39.2 hx3.1 hx3.2
  have t3 := tproj_lb (-71679/1000000) (997327/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (438691339/1000000000) _ _ _ _ (400789298611/250000000000) (193162164757/100000000000) (-350491889757/125000000000) (-254778691493/100000000000) (-1609388610339/1000000000000) (7067662753/5000000000) (-85920357099/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 2 s (by linarith) hs1 (-71679/1000000) (997327/1000000) (416605991029/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (3/4) (1) (4) (438691339/1000000000) (416605991029/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

set_option maxHeartbeats 8000000 in
theorem rcc10_0 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ 1) (h3 : (0) ≤ s.im) (h4 : s.im ≤ (4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  rcases le_total s.im (2) with hh | hh
  · 
    rcases le_total s.im (1) with hh | hh
    · 
      rcases le_total s.re (3/4) with hh | hh
      · 
        rcases le_total s.im (1/2) with hh | hh
        · 
          rcases le_total s.re (5/8) with hh | hh
          · 
            rcases le_total s.im (1/4) with hh | hh
            · 
              exact rcc10_0_b0 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcc10_0_b1 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            exact rcc10_0_b2 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          rcases le_total s.re (5/8) with hh | hh
          · 
            rcases le_total s.im (3/4) with hh | hh
            · 
              exact rcc10_0_b3 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcc10_0_b4 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            rcases le_total s.im (3/4) with hh | hh
            · 
              exact rcc10_0_b5 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcc10_0_b6 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
      · 
        rcases le_total s.im (1/2) with hh | hh
        · 
          exact rcc10_0_b7 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          exact rcc10_0_b8 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
    · 
      rcases le_total s.re (3/4) with hh | hh
      · 
        rcases le_total s.im (3/2) with hh | hh
        · 
          rcases le_total s.re (5/8) with hh | hh
          · 
            rcases le_total s.im (5/4) with hh | hh
            · 
              exact rcc10_0_b9 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcc10_0_b10 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            rcases le_total s.im (5/4) with hh | hh
            · 
              exact rcc10_0_b11 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcc10_0_b12 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          rcases le_total s.re (5/8) with hh | hh
          · 
            rcases le_total s.im (7/4) with hh | hh
            · 
              exact rcc10_0_b13 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcc10_0_b14 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            rcases le_total s.im (7/4) with hh | hh
            · 
              exact rcc10_0_b15 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcc10_0_b16 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
      · 
        rcases le_total s.im (3/2) with hh | hh
        · 
          rcases le_total s.re (7/8) with hh | hh
          · 
            rcases le_total s.im (5/4) with hh | hh
            · 
              exact rcc10_0_b17 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcc10_0_b18 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            exact rcc10_0_b19 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          rcases le_total s.re (7/8) with hh | hh
          · 
            rcases le_total s.im (7/4) with hh | hh
            · 
              exact rcc10_0_b20 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcc10_0_b21 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            exact rcc10_0_b22 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
  · 
    rcases le_total s.im (3) with hh | hh
    · 
      rcases le_total s.re (3/4) with hh | hh
      · 
        rcases le_total s.im (5/2) with hh | hh
        · 
          rcases le_total s.re (5/8) with hh | hh
          · 
            rcases le_total s.im (9/4) with hh | hh
            · 
              exact rcc10_0_b23 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcc10_0_b24 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            rcases le_total s.im (9/4) with hh | hh
            · 
              exact rcc10_0_b25 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcc10_0_b26 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          rcases le_total s.re (5/8) with hh | hh
          · 
            rcases le_total s.im (11/4) with hh | hh
            · 
              exact rcc10_0_b27 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcc10_0_b28 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            exact rcc10_0_b29 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
      · 
        rcases le_total s.im (5/2) with hh | hh
        · 
          rcases le_total s.re (7/8) with hh | hh
          · 
            exact rcc10_0_b30 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            exact rcc10_0_b31 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          exact rcc10_0_b32 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
    · 
      rcases le_total s.re (3/4) with hh | hh
      · 
        rcases le_total s.im (7/2) with hh | hh
        · 
          exact rcc10_0_b33 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          exact rcc10_0_b34 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
      · 
        rcases le_total s.im (7/2) with hh | hh
        · 
          exact rcc10_0_b35 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          exact rcc10_0_b36 s (by linarith) (by linarith) (by linarith) (by linarith) hs1

theorem rc_full_shot_10 : ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 0 < s.im → s.im ≤ (4) → riemannZeta s ≠ 0 := by
  intro s h1 h2 h3 h4
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  exact rcc10_0 s h1.le h2.le (by linarith) h4 hs1

end EM

#print axioms EM.rc_full_shot_10
