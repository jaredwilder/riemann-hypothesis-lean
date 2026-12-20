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


noncomputable def Re2 (σ t : ℝ) : ℝ := (σ-1) + (2:ℝ)^(-σ)/2*((σ+3)*Real.cos (t*Real.log 2) + t*Real.sin (t*Real.log 2))
noncomputable def Im2 (σ t : ℝ) : ℝ := t + (2:ℝ)^(-σ)/2*(t*Real.cos (t*Real.log 2) - (σ+3)*Real.sin (t*Real.log 2))
/-- Real-inequality certificate for the N = 2 second-order Euler-Maclaurin criterion. -/
def CE2 (σ t : ℝ) : Prop :=
  (σ^2+t^2)*((σ+1)^2+t^2)*((σ-1)^2+t^2)*((2:ℝ)^(-σ))^2*(σ+3)^2 < 2304*(σ+1)^2*(Re2 σ t^2 + Im2 σ t^2)

theorem zeta_ne_zero_E2 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) (hC : CE2 s.re s.im) :
    riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_EM2 2 (by norm_num) s h0 h1
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  set w : ℂ := (2:ℂ)^(-s) with hw
  have h2 : (2:ℂ)^(1-s) = 2*w := by
    rw [hw, Complex.cpow_sub _ _ (by norm_num), Complex.cpow_neg, Complex.cpow_one]; ring
  have h3 : (1:ℂ)/(((1:ℕ):ℂ)+1)^s = w := by
    rw [hw, Complex.cpow_neg]; norm_num
  have hsum : ∑ n ∈ Finset.range 2, 1 / ((n : ℂ) + 1) ^ s - ((2:ℕ):ℂ) ^ (-s) / 2 + ((2:ℕ) : ℂ) ^ (1 - s) / (s - 1)
      = ((s - 1) + w * (s + 3) / 2) / (s - 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_ofNat, h2]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one]
    rw [h3, ← hw]
    field_simp
    ring
  rw [hsum, norm_div]
  have hwre : w.re = (2:ℝ)^(-s.re)*Real.cos (s.im*Real.log 2) := by rw [hw, w_eq]
  have hwim : w.im = -((2:ℝ)^(-s.re)*Real.sin (s.im*Real.log 2)) := by rw [hw, w_eq]
  have hQ : ‖(s - 1) + w * (s + 3) / 2‖^2 = Re2 s.re s.im ^2 + Im2 s.re s.im ^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.add_im,
      Complex.sub_im, Complex.mul_im, Complex.one_im, Complex.div_re, Complex.div_im, hwre, hwim]
    unfold Re2 Im2
    norm_num
    ring
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hp2 : ‖s + 1‖^2 = (s.re+1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hun : 0 < ‖s - 1‖ := norm_pos_iff.2 hu
  set r : ℝ := (2:ℝ)^(-s.re) with hr
  have hrp : 0 < r := by positivity
  have hr1 : ((2:ℕ):ℝ) ^ (-(s.re+1)) = r / 2 := by
    rw [hr, show -(s.re+1) = -s.re + (-1) by ring, Real.rpow_add (by norm_num), Real.rpow_neg_one]; norm_num; ring
  have hr2 : ((2:ℕ):ℝ) ^ (-(s.re+2)) = r / 4 := by
    rw [hr, show -(s.re+2) = -s.re + (-2) by ring, Real.rpow_add (by norm_num),
      show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num, Real.rpow_intCast]; norm_num; ring
  rw [hr1, hr2]
  have hK : ‖s‖ * ‖s + 1‖ / 12 * (r / 4 + r / 2 / (s.re + 1)) =
      ‖s‖ * ‖s + 1‖ * r * (s.re + 3) / (48 * (s.re + 1)) := by
    field_simp; ring
  rw [hK, div_lt_div_iff₀ (by positivity) hun]
  have hA : 0 ≤ ‖(s - 1) + w * (s + 3) / 2‖ * (48 * (s.re + 1)) := by positivity
  apply lt_of_pow_lt_pow_left₀ 2 hA
  have e1 : (‖s‖ * ‖s + 1‖ * r * (s.re + 3) * ‖s - 1‖)^2 =
      (s.re^2+s.im^2)*((s.re+1)^2+s.im^2)*((s.re-1)^2+s.im^2)*r^2*(s.re+3)^2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hs2, hp2, hu2]; ring
  have e2 : (‖(s - 1) + w * (s + 3) / 2‖ * (48 * (s.re + 1)))^2 =
      2304*(s.re+1)^2*(Re2 s.re s.im ^2 + Im2 s.re s.im ^2) := by
    rw [mul_pow, hQ]; ring
  rw [e1, e2]
  unfold CE2 at hC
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


/-- Cauchy-Schwarz floor: a positive projection bounds the modulus. -/
theorem proj_floor (X Y α β ℓ : ℝ) (hab : α^2 + β^2 ≤ 1) (hl : 0 ≤ ℓ) (h : ℓ ≤ α*X + β*Y) :
    ℓ^2 ≤ X^2 + Y^2 := by
  have h1 : (α*X + β*Y)^2 ≤ (α^2+β^2)*(X^2+Y^2) := by nlinarith [sq_nonneg (α*Y - β*X)]
  have h2 : (α^2+β^2)*(X^2+Y^2) ≤ X^2 + Y^2 := by nlinarith [sq_nonneg X, sq_nonneg Y]
  have h3 : ℓ^2 ≤ (α*X + β*Y)^2 := pow_le_pow_left₀ hl h 2
  linarith

set_option maxHeartbeats 4000000 in
/-- Generic CE2 box step at one point (σ,τ): all constants are rationals checked by norm_num. -/
theorem boxE2_pt (σ τ a b t1 r0 r1 C0 C1 S0 S1 α β U0 U1 V0 V1 P0 R0 W0 ℓ K : ℝ)
    (ha : 0 < a) (h1 : a ≤ σ) (h2 : σ ≤ b) (hb : b ≤ 1) (h3 : 0 ≤ τ) (h4 : τ ≤ t1)
    (hr : r0 ≤ (2:ℝ)^(-σ) ∧ (2:ℝ)^(-σ) ≤ r1) (hr0 : 0 < r0)
    (hc : C0 ≤ Real.cos (τ * Real.log 2) ∧ Real.cos (τ * Real.log 2) ≤ C1)
    (hs : S0 ≤ Real.sin (τ * Real.log 2) ∧ Real.sin (τ * Real.log 2) ≤ S1)
    (hU : U0 ≤ α*(σ+3) + β*τ ∧ α*(σ+3) + β*τ ≤ U1)
    (hV : V0 ≤ α*τ - β*(σ+3) ∧ α*τ - β*(σ+3) ≤ V1)
    (hW : W0 ≤ α*(σ-1) + β*τ)
    (hab : α^2 + β^2 ≤ 1)
    (hP1 : P0 ≤ C0*U0) (hP2 : P0 ≤ C0*U1) (hP3 : P0 ≤ C1*U0) (hP4 : P0 ≤ C1*U1)
    (hR1 : R0 ≤ S0*V0) (hR2 : R0 ≤ S0*V1) (hR3 : R0 ≤ S1*V0) (hR4 : R0 ≤ S1*V1)
    (hl0 : 0 ≤ ℓ) (hl1 : ℓ ≤ W0 + r0*(P0+R0)/2) (hl2 : ℓ ≤ W0 + r1*(P0+R0)/2)
    (hK : (b^2+t1^2)*((b+1)^2+t1^2)*((1-a)^2+t1^2)*r1^2*(b+3)^2 ≤ K)
    (hfin : K < 2304*(a+1)^2*ℓ^2) : CE2 σ τ := by
  unfold CE2 Re2 Im2
  set r := (2:ℝ)^(-σ) with hrdef
  set c := Real.cos (τ * Real.log 2)
  set S := Real.sin (τ * Real.log 2)
  have hcU := mul_lb c (α*(σ+3) + β*τ) C0 C1 U0 U1 P0 hc.1 hc.2 hU.1 hU.2 hP1 hP2 hP3 hP4
  have hsV := mul_lb S (α*τ - β*(σ+3)) S0 S1 V0 V1 R0 hs.1 hs.2 hV.1 hV.2 hR1 hR2 hR3 hR4
  set X := c*(α*(σ+3) + β*τ) + S*(α*τ - β*(σ+3)) with hX
  have hX0 : P0 + R0 ≤ X := by rw [hX]; linarith
  have hrX : min (r0*(P0+R0)) (r1*(P0+R0)) ≤ r*X := by
    rcases le_total 0 (P0+R0) with h | h
    · have : r0*(P0+R0) ≤ r*X := by
        calc r0*(P0+R0) ≤ r*(P0+R0) := mul_le_mul_of_nonneg_right hr.1 h
          _ ≤ r*X := mul_le_mul_of_nonneg_left hX0 (by linarith [hr.1])
      exact (min_le_left _ _).trans this
    · have : r1*(P0+R0) ≤ r*X := by
        calc r1*(P0+R0) ≤ r*(P0+R0) := mul_le_mul_of_nonpos_right hr.2 h
          _ ≤ r*X := mul_le_mul_of_nonneg_left hX0 (by linarith [hr.1])
      exact (min_le_right _ _).trans this
  have hproj : ℓ ≤ α*((σ-1) + r/2*((σ+3)*c + τ*S)) + β*(τ + r/2*(τ*c - (σ+3)*S)) := by
    have e : α*((σ-1) + r/2*((σ+3)*c + τ*S)) + β*(τ + r/2*(τ*c - (σ+3)*S)) =
        (α*(σ-1) + β*τ) + r*X/2 := by rw [hX]; ring
    rw [e]
    rcases min_choice (r0*(P0+R0)) (r1*(P0+R0)) with hm | hm
    · rw [hm] at hrX; linarith
    · rw [hm] at hrX; linarith
  have hQ := proj_floor _ _ α β ℓ hab hl0 hproj
  have hrp : 0 < r := lt_of_lt_of_le hr0 hr.1
  have hr2 : r^2 ≤ r1^2 := pow_le_pow_left₀ hrp.le hr.2 2
  have hτ0 : 0 ≤ τ := h3
  have s1 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
  have s2 : τ^2 ≤ t1^2 := pow_le_pow_left₀ hτ0 h4 2
  have s3 : (σ+1)^2 ≤ (b+1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have s4 : (1-σ)^2 ≤ (1-a)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e4 : (σ+3)^2 ≤ (b+3)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e5 : (a+1)^2 ≤ (σ+1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e1 : σ^2+τ^2 ≤ b^2+t1^2 := by linarith
  have e2 : (σ+1)^2+τ^2 ≤ (b+1)^2+t1^2 := by linarith
  have e3 : (σ-1)^2+τ^2 ≤ (1-a)^2+t1^2 := by
    have : (σ-1)^2 = (1-σ)^2 := by ring
    linarith
  have hL : (σ^2+τ^2)*((σ+1)^2+τ^2)*((σ-1)^2+τ^2)*r^2*(σ+3)^2 ≤
      (b^2+t1^2)*((b+1)^2+t1^2)*((1-a)^2+t1^2)*r1^2*(b+3)^2 := by
    have p1 : 0 ≤ σ^2+τ^2 := by positivity
    have p2 : 0 ≤ (σ+1)^2+τ^2 := by positivity
    have p3 : 0 ≤ (σ-1)^2+τ^2 := by positivity
    apply mul_le_mul _ e4 (by positivity) (by positivity)
    apply mul_le_mul _ hr2 (by positivity) (by positivity)
    apply mul_le_mul _ e3 p3 (by positivity)
    exact mul_le_mul e1 e2 p2 (by positivity)
  have hR : 2304*(a+1)^2*ℓ^2 ≤ 2304*(σ+1)^2*(((σ-1) + r/2*((σ+3)*c + τ*S))^2 + (τ + r/2*(τ*c - (σ+3)*S))^2) := by
    have := mul_le_mul e5 hQ (sq_nonneg ℓ) (by positivity)
    linarith
  linarith


theorem rpow_encl (σ : ℝ) (ka kb : ℕ) (r0 r1 : ℝ) (hr0 : 0 < r0) (hr1 : 0 < r1)
    (hr0' : r0^64 * 2^kb ≤ 1) (hr1' : 1 ≤ r1^64 * 2^ka)
    (h1 : (ka:ℝ)/64 ≤ σ) (h2 : σ ≤ (kb:ℝ)/64) : r0 ≤ (2:ℝ)^(-σ) ∧ (2:ℝ)^(-σ) ≤ r1 := by
  have hlo := two_rpow_lo r0 kb 64 hr0.le (by norm_num) (by exact_mod_cast hr0')
  have hhi := two_rpow_hi r1 ka 64 hr1.le (by norm_num) (by exact_mod_cast hr1')
  push_cast at hlo hhi
  constructor
  · exact le_trans hlo (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  · exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hhi

theorem phase_bound (τ t0 t1 xc δ : ℝ) (h3 : t0 ≤ τ) (h4 : τ ≤ t1) (ht0 : 0 ≤ t0)
    (hlo : xc - δ ≤ t0 * (6931471803/10000000000)) (hhi : t1 * (6931471808/10000000000) ≤ xc + δ) :
    xc - δ ≤ τ * Real.log 2 ∧ τ * Real.log 2 ≤ xc + δ := by
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  have hτ : 0 ≤ τ := le_trans ht0 h3
  constructor
  · nlinarith
  · nlinarith


theorem w_eq3 (s : ℂ) : (3:ℂ)^(-s) = ⟨(3:ℝ)^(-s.re)*Real.cos (s.im*Real.log 3), -((3:ℝ)^(-s.re)*Real.sin (s.im*Real.log 3))⟩ := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num)]
  have hre : (Complex.log 3).re = Real.log 3 := by
    rw [Complex.log_re]; simp
  have him : (Complex.log 3).im = 0 := by
    rw [Complex.log_im]; simpa using Complex.arg_ofReal_of_nonneg (x := 3) (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Complex.ext
  · simp [Complex.exp_re, hre, him, mul_comm]
  · simp [Complex.exp_im, hre, him, mul_comm]

noncomputable def Re3 (σ t : ℝ) : ℝ := (σ-1)
  + (2:ℝ)^(-σ)*((σ-1)*Real.cos (t*Real.log 2) + t*Real.sin (t*Real.log 2))
  + (3:ℝ)^(-σ)/2*((σ+5)*Real.cos (t*Real.log 3) + t*Real.sin (t*Real.log 3))
noncomputable def Im3 (σ t : ℝ) : ℝ := t
  + (2:ℝ)^(-σ)*(t*Real.cos (t*Real.log 2) - (σ-1)*Real.sin (t*Real.log 2))
  + (3:ℝ)^(-σ)/2*(t*Real.cos (t*Real.log 3) - (σ+5)*Real.sin (t*Real.log 3))
/-- Real-inequality certificate for the N = 3 second-order Euler-Maclaurin criterion. -/
def CE3 (σ t : ℝ) : Prop :=
  (σ^2+t^2)*((σ+1)^2+t^2)*((σ-1)^2+t^2)*((3:ℝ)^(-σ))^2*(σ+4)^2 < 11664*(σ+1)^2*(Re3 σ t^2 + Im3 σ t^2)

theorem zeta_ne_zero_E3 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) (hC : CE3 s.re s.im) :
    riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_EM2 3 (by norm_num) s h0 h1
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  set w : ℂ := (2:ℂ)^(-s) with hw
  set v : ℂ := (3:ℂ)^(-s) with hv
  have h2 : (1:ℂ)/(((1:ℕ):ℂ)+1)^s = w := by
    rw [hw, Complex.cpow_neg]; norm_num
  have h3 : (1:ℂ)/((2:ℂ)+1)^s = v := by
    rw [hv, Complex.cpow_neg]; norm_num
  have h4 : (3:ℂ)^(1-s) = 3*v := by
    rw [hv, Complex.cpow_sub _ _ (by norm_num), Complex.cpow_neg, Complex.cpow_one]; ring
  have hsum : ∑ n ∈ Finset.range 3, 1 / ((n : ℂ) + 1) ^ s - ((3:ℕ):ℂ) ^ (-s) / 2 + ((3:ℕ) : ℂ) ^ (1 - s) / (s - 1)
      = ((s - 1) + (s - 1) * w + v * (s + 5) / 2) / (s - 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_ofNat, h4]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one]
    rw [h3, ← hv]
    clear_value w v
    field_simp
    ring
  rw [hsum, norm_div]
  have hwre : w.re = (2:ℝ)^(-s.re)*Real.cos (s.im*Real.log 2) := by rw [hw, w_eq]
  have hwim : w.im = -((2:ℝ)^(-s.re)*Real.sin (s.im*Real.log 2)) := by rw [hw, w_eq]
  have hvre : v.re = (3:ℝ)^(-s.re)*Real.cos (s.im*Real.log 3) := by rw [hv, w_eq3]
  have hvim : v.im = -((3:ℝ)^(-s.re)*Real.sin (s.im*Real.log 3)) := by rw [hv, w_eq3]
  have hQ : ‖(s - 1) + (s - 1) * w + v * (s + 5) / 2‖^2 = Re3 s.re s.im ^2 + Im3 s.re s.im ^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.add_im,
      Complex.sub_im, Complex.mul_im, Complex.one_im, Complex.div_re, Complex.div_im, hwre, hwim, hvre, hvim]
    unfold Re3 Im3
    norm_num
    ring
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hp2 : ‖s + 1‖^2 = (s.re+1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hun : 0 < ‖s - 1‖ := norm_pos_iff.2 hu
  set r : ℝ := (3:ℝ)^(-s.re) with hr
  have hrp : 0 < r := by positivity
  have hr1 : ((3:ℕ):ℝ) ^ (-(s.re+1)) = r / 3 := by
    rw [hr, show -(s.re+1) = -s.re + (-1) by ring, Real.rpow_add (by norm_num), Real.rpow_neg_one]; norm_num; ring
  have hr2 : ((3:ℕ):ℝ) ^ (-(s.re+2)) = r / 9 := by
    rw [hr, show -(s.re+2) = -s.re + (-2) by ring, Real.rpow_add (by norm_num),
      show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num, Real.rpow_intCast]; norm_num; ring
  rw [hr1, hr2]
  have hK : ‖s‖ * ‖s + 1‖ / 12 * (r / 9 + r / 3 / (s.re + 1)) =
      ‖s‖ * ‖s + 1‖ * r * (s.re + 4) / (108 * (s.re + 1)) := by
    field_simp; ring
  rw [hK, div_lt_div_iff₀ (by positivity) hun]
  have hA : 0 ≤ ‖(s - 1) + (s - 1) * w + v * (s + 5) / 2‖ * (108 * (s.re + 1)) := by positivity
  apply lt_of_pow_lt_pow_left₀ 2 hA
  have e1 : (‖s‖ * ‖s + 1‖ * r * (s.re + 4) * ‖s - 1‖)^2 =
      (s.re^2+s.im^2)*((s.re+1)^2+s.im^2)*((s.re-1)^2+s.im^2)*r^2*(s.re+4)^2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hs2, hp2, hu2]; ring
  have e2 : (‖(s - 1) + (s - 1) * w + v * (s + 5) / 2‖ * (108 * (s.re + 1)))^2 =
      11664*(s.re+1)^2*(Re3 s.re s.im ^2 + Im3 s.re s.im ^2) := by
    rw [mul_pow, hQ]; ring
  rw [e1, e2]
  unfold CE3 at hC
  linarith

theorem three_rpow_lo (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : q^m * 3^k ≤ 1) :
    q ≤ (3:ℝ)^(-((k:ℝ)/m)) := by
  have h2 : (0:ℝ) < 3^k := by positivity
  have e : ((3:ℝ)^(-((k:ℝ)/m)))^m = 1 / 3^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]; simp
  have hp : 0 ≤ (3:ℝ)^(-((k:ℝ)/m)) := by positivity
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hp (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : q^m ≤ 1 / 3^k := by rw [le_div_iff₀ h2]; exact h
  linarith

theorem three_rpow_hi (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : 1 ≤ q^m * 3^k) :
    (3:ℝ)^(-((k:ℝ)/m)) ≤ q := by
  have h2 : (0:ℝ) < 3^k := by positivity
  have e : ((3:ℝ)^(-((k:ℝ)/m)))^m = 1 / 3^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]; simp
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hq (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : 1 / 3^k ≤ q^m := by rw [div_le_iff₀ h2]; linarith
  linarith

theorem rpow3_encl (σ : ℝ) (ka kb : ℕ) (r0 r1 : ℝ) (hr0 : 0 < r0) (hr1 : 0 < r1)
    (hr0' : r0^64 * 3^kb ≤ 1) (hr1' : 1 ≤ r1^64 * 3^ka)
    (h1 : (ka:ℝ)/64 ≤ σ) (h2 : σ ≤ (kb:ℝ)/64) : r0 ≤ (3:ℝ)^(-σ) ∧ (3:ℝ)^(-σ) ≤ r1 := by
  have hlo := three_rpow_lo r0 kb 64 hr0.le (by norm_num) (by exact_mod_cast hr0')
  have hhi := three_rpow_hi r1 ka 64 hr1.le (by norm_num) (by exact_mod_cast hr1')
  push_cast at hlo hhi
  constructor
  · exact le_trans hlo (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  · exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hhi

theorem phase_bound3 (τ t0 t1 xc δ : ℝ) (h3 : t0 ≤ τ) (h4 : τ ≤ t1) (ht0 : 0 ≤ t0)
    (hlo : xc - δ ≤ t0 * (10986122883/10000000000)) (hhi : t1 * (10986122890/10000000000) ≤ xc + δ) :
    xc - δ ≤ τ * Real.log 3 ∧ τ * Real.log 3 ≤ xc + δ := by
  have l := RCL.log3_encl
  have hτ : 0 ≤ τ := le_trans ht0 h3
  constructor
  · nlinarith [l.1]
  · nlinarith [l.2]

/-- linear lower bound of r * X from a lower bound X0 of X and r ∈ [r0,r1], r0 > 0. -/
theorem scal_lb (r X r0 r1 X0 m : ℝ) (hr : r0 ≤ r ∧ r ≤ r1) (hr0 : 0 < r0) (hX : X0 ≤ X)
    (h1 : m ≤ r0*X0) (h2 : m ≤ r1*X0) : m ≤ r*X := by
  rcases le_total 0 X0 with h | h
  · nlinarith [mul_le_mul_of_nonneg_right hr.1 h, mul_le_mul_of_nonneg_left hX (le_trans hr0.le hr.1)]
  · nlinarith [mul_le_mul_of_nonpos_right hr.2 h, mul_le_mul_of_nonneg_left hX (le_trans hr0.le hr.1)]

set_option maxHeartbeats 4000000 in
/-- Generic CE3 box step at one point (σ,τ). -/
theorem boxE3_pt (σ τ a b t1 p0 p1 r0 r1 C0 C1 S0 S1 D0 D1 T0 T1 α β
      A0 A1 B0 B1 E0 E1 G0 G1 Pc Ps Qc Qs PA PB W0 m2 m3 ℓ K : ℝ)
    (ha : 0 < a) (h1 : a ≤ σ) (h2 : σ ≤ b) (hb : b ≤ 1) (h3 : 0 ≤ τ) (h4 : τ ≤ t1)
    (hp : p0 ≤ (2:ℝ)^(-σ) ∧ (2:ℝ)^(-σ) ≤ p1) (hp0 : 0 < p0)
    (hr : r0 ≤ (3:ℝ)^(-σ) ∧ (3:ℝ)^(-σ) ≤ r1) (hr0 : 0 < r0)
    (hc : C0 ≤ Real.cos (τ * Real.log 2) ∧ Real.cos (τ * Real.log 2) ≤ C1)
    (hs : S0 ≤ Real.sin (τ * Real.log 2) ∧ Real.sin (τ * Real.log 2) ≤ S1)
    (hd : D0 ≤ Real.cos (τ * Real.log 3) ∧ Real.cos (τ * Real.log 3) ≤ D1)
    (ht : T0 ≤ Real.sin (τ * Real.log 3) ∧ Real.sin (τ * Real.log 3) ≤ T1)
    (hA : A0 ≤ α*(σ-1) + β*τ ∧ α*(σ-1) + β*τ ≤ A1)
    (hB : B0 ≤ α*τ - β*(σ-1) ∧ α*τ - β*(σ-1) ≤ B1)
    (hE : E0 ≤ α*(σ+5) + β*τ ∧ α*(σ+5) + β*τ ≤ E1)
    (hG : G0 ≤ α*τ - β*(σ+5) ∧ α*τ - β*(σ+5) ≤ G1)
    (hW : W0 ≤ α*(σ-1) + β*τ)
    (hab : α^2 + β^2 ≤ 1)
    (hPc1 : Pc ≤ C0*A0) (hPc2 : Pc ≤ C0*A1) (hPc3 : Pc ≤ C1*A0) (hPc4 : Pc ≤ C1*A1)
    (hPs1 : Ps ≤ S0*B0) (hPs2 : Ps ≤ S0*B1) (hPs3 : Ps ≤ S1*B0) (hPs4 : Ps ≤ S1*B1)
    (hQc1 : Qc ≤ D0*E0) (hQc2 : Qc ≤ D0*E1) (hQc3 : Qc ≤ D1*E0) (hQc4 : Qc ≤ D1*E1)
    (hQs1 : Qs ≤ T0*G0) (hQs2 : Qs ≤ T0*G1) (hQs3 : Qs ≤ T1*G0) (hQs4 : Qs ≤ T1*G1)
    (hPA : PA = Pc + Ps) (hPB : PB = Qc + Qs)
    (hm2a : m2 ≤ p0*PA) (hm2b : m2 ≤ p1*PA) (hm3a : m3 ≤ r0*PB/2) (hm3b : m3 ≤ r1*PB/2)
    (hl0 : 0 ≤ ℓ) (hl : ℓ ≤ W0 + m2 + m3)
    (hK : (b^2+t1^2)*((b+1)^2+t1^2)*((1-a)^2+t1^2)*r1^2*(b+4)^2 ≤ K)
    (hfin : K < 11664*(a+1)^2*ℓ^2) : CE3 σ τ := by
  unfold CE3 Re3 Im3
  set p := (2:ℝ)^(-σ)
  set r := (3:ℝ)^(-σ)
  set c := Real.cos (τ * Real.log 2)
  set S := Real.sin (τ * Real.log 2)
  set d := Real.cos (τ * Real.log 3)
  set T := Real.sin (τ * Real.log 3)
  have hcA := mul_lb c (α*(σ-1) + β*τ) C0 C1 A0 A1 Pc hc.1 hc.2 hA.1 hA.2 hPc1 hPc2 hPc3 hPc4
  have hsB := mul_lb S (α*τ - β*(σ-1)) S0 S1 B0 B1 Ps hs.1 hs.2 hB.1 hB.2 hPs1 hPs2 hPs3 hPs4
  have hdE := mul_lb d (α*(σ+5) + β*τ) D0 D1 E0 E1 Qc hd.1 hd.2 hE.1 hE.2 hQc1 hQc2 hQc3 hQc4
  have htG := mul_lb T (α*τ - β*(σ+5)) T0 T1 G0 G1 Qs ht.1 ht.2 hG.1 hG.2 hQs1 hQs2 hQs3 hQs4
  have hXA : PA ≤ c*(α*(σ-1) + β*τ) + S*(α*τ - β*(σ-1)) := by rw [hPA]; linarith
  have hXB : PB ≤ d*(α*(σ+5) + β*τ) + T*(α*τ - β*(σ+5)) := by rw [hPB]; linarith
  have h2m := scal_lb p _ p0 p1 PA m2 hp hp0 hXA hm2a hm2b
  have h3m := scal_lb r _ r0 r1 PB (2*m3) hr hr0 hXB (by linarith) (by linarith)
  have hproj : ℓ ≤ α*((σ-1) + p*((σ-1)*c + τ*S) + r/2*((σ+5)*d + τ*T))
      + β*(τ + p*(τ*c - (σ-1)*S) + r/2*(τ*d - (σ+5)*T)) := by
    have e : α*((σ-1) + p*((σ-1)*c + τ*S) + r/2*((σ+5)*d + τ*T))
      + β*(τ + p*(τ*c - (σ-1)*S) + r/2*(τ*d - (σ+5)*T)) =
        (α*(σ-1) + β*τ) + p*(c*(α*(σ-1) + β*τ) + S*(α*τ - β*(σ-1)))
          + r*(d*(α*(σ+5) + β*τ) + T*(α*τ - β*(σ+5)))/2 := by ring
    rw [e]; linarith
  have hQ := proj_floor _ _ α β ℓ hab hl0 hproj
  have hrp : 0 < r := lt_of_lt_of_le hr0 hr.1
  have hr2 : r^2 ≤ r1^2 := pow_le_pow_left₀ hrp.le hr.2 2
  have hτ0 : 0 ≤ τ := h3
  have s1 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
  have s2 : τ^2 ≤ t1^2 := pow_le_pow_left₀ hτ0 h4 2
  have s3 : (σ+1)^2 ≤ (b+1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have s4 : (1-σ)^2 ≤ (1-a)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e4 : (σ+4)^2 ≤ (b+4)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e5 : (a+1)^2 ≤ (σ+1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e1 : σ^2+τ^2 ≤ b^2+t1^2 := by linarith
  have e2 : (σ+1)^2+τ^2 ≤ (b+1)^2+t1^2 := by linarith
  have e3 : (σ-1)^2+τ^2 ≤ (1-a)^2+t1^2 := by
    have : (σ-1)^2 = (1-σ)^2 := by ring
    linarith
  have hL : (σ^2+τ^2)*((σ+1)^2+τ^2)*((σ-1)^2+τ^2)*r^2*(σ+4)^2 ≤
      (b^2+t1^2)*((b+1)^2+t1^2)*((1-a)^2+t1^2)*r1^2*(b+4)^2 := by
    have p2 : 0 ≤ (σ+1)^2+τ^2 := by positivity
    have p3 : 0 ≤ (σ-1)^2+τ^2 := by positivity
    apply mul_le_mul _ e4 (by positivity) (by positivity)
    apply mul_le_mul _ hr2 (by positivity) (by positivity)
    apply mul_le_mul _ e3 p3 (by positivity)
    exact mul_le_mul e1 e2 p2 (by positivity)
  have hR := mul_le_mul e5 hQ (sq_nonneg ℓ) (by positivity)
  linarith

theorem cs_0 : ((12394713469853/12500000000000) ≤ Real.cos (133/1024) ∧ Real.cos (133/1024) ≤ (24789426966939/25000000000000)) ∧ ((518071772123/4000000000000) ≤ Real.sin (133/1024) ∧ Real.sin (133/1024) ≤ (6475897154279/50000000000000)) := by
  have h0 := trig_base (133/262144) (49999993564779/50000000000000) (99999987129559/100000000000000) (10147094291/20000000000000) (50735471457/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (133/262144) (49999993564779/50000000000000) (99999987129559/100000000000000) (10147094291/20000000000000) (50735471457/100000000000000) (99999974259117/100000000000000) (1249999678239/1250000000000) (49999974259117/50000000000000) (624999678239/625000000000) (2029418597/2000000000000) (20294185971/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(133/262144) = (133/131072) by norm_num] at h1
  have h2 := trig_dbl (133/131072) (49999974259117/50000000000000) (624999678239/625000000000) (2029418597/2000000000000) (20294185971/20000000000000) (49999948518247/50000000000000) (99999897036507/100000000000000) (24999948518247/25000000000000) (49999897036507/50000000000000) (202941755221/100000000000000) (6341929851/3125000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(133/131072) = (133/65536) by norm_num] at h2
  have h3 := trig_dbl (133/65536) (24999948518247/25000000000000) (49999897036507/50000000000000) (202941755221/100000000000000) (6341929851/3125000000000) (124999485183/125000000000) (99999588146453/100000000000000) (62499485183/62500000000) (49999588146453/50000000000000) (202941337309/50000000000000) (405882674641/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(133/65536) = (133/32768) by norm_num] at h3
  have h4 := trig_dbl (133/32768) (62499485183/62500000000) (49999588146453/50000000000000) (202941337309/50000000000000) (405882674641/100000000000000) (195309282407/195312500000) (99998352592597/100000000000000) (97653032407/97656250000) (49998352592597/50000000000000) (405879331333/50000000000000) (405879331357/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(133/32768) = (133/16384) by norm_num] at h4
  have h5 := trig_dbl (133/16384) (97653032407/97656250000) (49998352592597/50000000000000) (405879331333/50000000000000) (405879331357/50000000000000) (49996705239047/50000000000000) (99993410478947/100000000000000) (24996705239047/25000000000000) (49993410478947/50000000000000) (324692766687/20000000000000) (1623463833539/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(133/16384) = (133/8192) by norm_num] at h5
  have h6 := trig_dbl (133/8192) (24996705239047/25000000000000) (49993410478947/50000000000000) (324692766687/20000000000000) (1623463833539/100000000000000) (99973643649247/100000000000000) (4998682182633/5000000000000) (49973643649247/50000000000000) (2498682182633/2500000000000) (64929995057/2000000000000) (1623249876557/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(133/8192) = (133/4096) by norm_num] at h6
  have h7 := trig_dbl (133/4096) (49973643649247/50000000000000) (2498682182633/2500000000000) (64929995057/2000000000000) (1623249876557/50000000000000) (99894602383277/100000000000000) (49947301198461/50000000000000) (49894602383277/50000000000000) (24947301198461/25000000000000) (6489576870251/100000000000000) (6489576871223/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(133/4096) = (133/2048) by norm_num] at h7
  have h8 := trig_dbl (133/2048) (49894602383277/50000000000000) (24947301198461/25000000000000) (6489576870251/100000000000000) (6489576871223/100000000000000) (24894713469853/25000000000000) (49789426966939/50000000000000) (12394713469853/12500000000000) (24789426966939/25000000000000) (518071772123/4000000000000) (6475897154279/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(133/2048) = (133/1024) by norm_num] at h8
  exact h8

theorem cs_1 : ((48942286844259/50000000000000) ≤ Real.cos (211/1024) ∧ Real.cos (211/1024) ≤ (12235571765281/12500000000000)) ∧ ((10229982481659/50000000000000) ≤ Real.sin (211/1024) ∧ Real.sin (211/1024) ≤ (20459964994727/100000000000000)) := by
  have h0 := trig_base (211/262144) (49999983803353/50000000000000) (12499995950839/12500000000000) (80490103611/100000000000000) (1257657869/1562500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (211/262144) (49999983803353/50000000000000) (12499995950839/12500000000000) (80490103611/100000000000000) (1257657869/1562500000000) (49999967606711/50000000000000) (19999987042687/20000000000000) (24999967606711/25000000000000) (9999987042687/10000000000000) (6439206203/4000000000000) (80490077543/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(211/262144) = (211/131072) by norm_num] at h1
  have h2 := trig_dbl (211/131072) (24999967606711/25000000000000) (9999987042687/10000000000000) (6439206203/4000000000000) (80490077543/50000000000000) (19999948170771/20000000000000) (24999935213477/25000000000000) (9999948170771/10000000000000) (12499935213477/12500000000000) (12878395719/4000000000000) (160979946499/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(211/131072) = (211/65536) by norm_num] at h2
  have h3 := trig_dbl (211/65536) (9999948170771/10000000000000) (12499935213477/12500000000000) (12878395719/4000000000000) (160979946499/50000000000000) (49999481709053/50000000000000) (99998963418319/100000000000000) (24999481709053/25000000000000) (49998963418319/50000000000000) (643916448563/100000000000000) (643916448611/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(211/65536) = (211/32768) by norm_num] at h3
  have h4 := trig_dbl (211/32768) (24999481709053/25000000000000) (49998963418319/50000000000000) (643916448563/100000000000000) (643916448611/100000000000000) (24998963428851/25000000000000) (99995853716257/100000000000000) (12498963428851/12500000000000) (49995853716257/50000000000000) (8048788739/625000000000) (1287806198343/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(211/32768) = (211/16384) by norm_num] at h4
  have h5 := trig_dbl (211/16384) (12498963428851/12500000000000) (49995853716257/50000000000000) (8048788739/625000000000) (1287806198343/100000000000000) (99983415549283/100000000000000) (19996683110539/20000000000000) (49983415549283/50000000000000) (9996683110539/10000000000000) (2575398812039/100000000000000) (257539881229/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(211/16384) = (211/8192) by norm_num] at h5
  have h6 := trig_dbl (211/8192) (49983415549283/50000000000000) (9996683110539/10000000000000) (2575398812039/100000000000000) (257539881229/10000000000000) (24983418299723/25000000000000) (12491709151567/12500000000000) (12483418299723/12500000000000) (6241709151567/6250000000000) (5149089161091/100000000000000) (1029817832389/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(211/8192) = (211/4096) by norm_num] at h6
  have h7 := trig_dbl (211/4096) (12483418299723/12500000000000) (6241709151567/6250000000000) (5149089161091/100000000000000) (1029817832389/20000000000000) (99734868765349/100000000000000) (49867434409927/50000000000000) (49734868765349/50000000000000) (24867434409927/25000000000000) (5142258708837/50000000000000) (10284517422191/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(211/4096) = (211/2048) by norm_num] at h7
  have h8 := trig_dbl (211/2048) (49734868765349/50000000000000) (24867434409927/25000000000000) (5142258708837/50000000000000) (10284517422191/100000000000000) (98942286844259/100000000000000) (24735571765281/25000000000000) (48942286844259/50000000000000) (12235571765281/12500000000000) (10229982481659/50000000000000) (20459964994727/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(211/2048) = (211/1024) by norm_num] at h8
  exact h8

theorem cs_2 : ((46247494207949/50000000000000) ≤ Real.cos (1597/4096) ∧ Real.cos (1597/4096) ≤ (46247494932053/50000000000000)) ∧ ((9502226400463/25000000000000) ≤ Real.sin (1597/4096) ∧ Real.sin (1597/4096) ≤ (1187778306079/3125000000000)) := by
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
  exact h9

theorem cs_3 : ((40754263931213/50000000000000) ≤ Real.cos (2531/4096) ∧ Real.cos (2531/4096) ≤ (5094283155259/6250000000000)) ∧ ((11586819416209/20000000000000) ≤ Real.sin (2531/4096) ∧ Real.sin (2531/4096) ≤ (57934097639131/100000000000000)) := by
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
  exact h10

theorem cs_4 : ((41686682061057/50000000000000) ≤ Real.cos (599/1024) ∧ Real.cos (599/1024) ≤ (8337336676171/10000000000000)) ∧ ((55216681216059/100000000000000) ≤ Real.sin (599/1024) ∧ Real.sin (599/1024) ≤ (55216681745763/100000000000000)) := by
  have h0 := trig_base (599/1048576) (99999983683619/100000000000000) (99999983683621/100000000000000) (11425017689/20000000000000) (57125088447/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (599/1048576) (99999983683619/100000000000000) (99999983683621/100000000000000) (11425017689/20000000000000) (57125088447/100000000000000) (2499999184181/2500000000000) (19999993473449/20000000000000) (1249999184181/1250000000000) (9999993473449/10000000000000) (14281269781/12500000000000) (114250158253/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(599/1048576) = (599/524288) by norm_num] at h1
  have h2 := trig_dbl (599/524288) (1249999184181/1250000000000) (9999993473449/10000000000000) (14281269781/12500000000000) (114250158253/100000000000000) (49999934734501/50000000000000) (99999869469023/100000000000000) (24999934734501/25000000000000) (49999869469023/50000000000000) (57125041841/25000000000000) (1828001339/800000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(599/524288) = (599/262144) by norm_num] at h2
  have h3 := trig_dbl (599/262144) (24999934734501/25000000000000) (49999869469023/50000000000000) (57125041841/25000000000000) (1828001339/800000000000) (99999477876689/100000000000000) (49999738938387/50000000000000) (49999477876689/50000000000000) (24999738938387/25000000000000) (456999141673/100000000000000) (7140611589/1562500000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(599/262144) = (599/131072) by norm_num] at h3
  have h4 := trig_dbl (599/131072) (49999477876689/50000000000000) (24999738938387/25000000000000) (456999141673/100000000000000) (7140611589/1562500000000) (4999895575883/5000000000000) (99997911518001/100000000000000) (2499895575883/2500000000000) (49997911518001/50000000000000) (913988738949/100000000000000) (456994369499/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(599/131072) = (599/65536) by norm_num] at h4
  have h5 := trig_dbl (599/65536) (2499895575883/2500000000000) (49997911518001/50000000000000) (913988738949/100000000000000) (456994369499/50000000000000) (9999164624511/10000000000000) (3999665849859/4000000000000) (4999164624511/5000000000000) (1999665849859/2000000000000) (456975280981/25000000000000) (365580224807/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(599/65536) = (599/32768) by norm_num] at h5
  have h6 := trig_dbl (599/32768) (4999164624511/5000000000000) (1999665849859/2000000000000) (456975280981/25000000000000) (365580224807/20000000000000) (12495823471481/12500000000000) (24991646944327/25000000000000) (6245823471481/6250000000000) (12491646944327/12500000000000) (3655191454329/100000000000000) (913797863663/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(599/32768) = (599/16384) by norm_num] at h6
  have h7 := trig_dbl (599/16384) (6245823471481/6250000000000) (12491646944327/12500000000000) (3655191454329/100000000000000) (913797863663/25000000000000) (99866395742471/100000000000000) (49933197882149/50000000000000) (49866395742471/50000000000000) (24933197882149/25000000000000) (292219911401/4000000000000) (730549778647/10000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(599/16384) = (599/8192) by norm_num] at h7
  have h8 := trig_dbl (599/8192) (49866395742471/50000000000000) (24933197882149/25000000000000) (292219911401/4000000000000) (730549778647/10000000000000) (99466296973789/100000000000000) (194270111447/195312500000) (49466296973789/50000000000000) (96613861447/97656250000) (1821494218219/12500000000000) (14571953755013/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(599/8192) = (599/4096) by norm_num] at h8
  have h9 := trig_dbl (599/4096) (49466296973789/50000000000000) (96613861447/97656250000) (1821494218219/12500000000000) (14571953755013/100000000000000) (97876581451963/100000000000000) (48938290898273/50000000000000) (47876581451963/50000000000000) (23938290898273/25000000000000) (28832823659027/100000000000000) (14416411864053/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(599/4096) = (599/2048) by norm_num] at h9
  have h10 := trig_dbl (599/2048) (47876581451963/50000000000000) (23938290898273/25000000000000) (28832823659027/100000000000000) (14416411864053/50000000000000) (91686682061057/100000000000000) (18337336676171/20000000000000) (41686682061057/50000000000000) (8337336676171/10000000000000) (55216681216059/100000000000000) (55216681745763/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(599/2048) = (599/1024) by norm_num] at h10
  exact h10

theorem cs_5 : ((6002345246703/10000000000000) ≤ Real.cos (3797/4096) ∧ Real.cos (3797/4096) ≤ (30011729702019/50000000000000)) ∧ ((39991199323419/50000000000000) ≤ Real.sin (3797/4096) ∧ Real.sin (3797/4096) ≤ (999780011651/1250000000000)) := by
  have h0 := trig_base (3797/4194304) (6249997438989/6250000000000) (99999959023831/100000000000000) (22631880529/25000000000000) (22631880531/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (3797/4194304) (6249997438989/6250000000000) (99999959023831/100000000000000) (22631880529/25000000000000) (22631880531/25000000000000) (6249994877979/6250000000000) (99999918047679/100000000000000) (3124994877979/3125000000000) (49999918047679/50000000000000) (90527485021/50000000000000) (181054970059/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/4194304) = (3797/2097152) by norm_num] at h1
  have h2 := trig_dbl (3797/2097152) (3124994877979/3125000000000) (49999918047679/50000000000000) (90527485021/50000000000000) (181054970059/100000000000000) (24999918047731/25000000000000) (19999934438197/20000000000000) (12499918047731/12500000000000) (9999934438197/10000000000000) (45263668321/12500000000000) (362109346603/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/2097152) = (3797/1048576) by norm_num] at h2
  have h3 := trig_dbl (3797/1048576) (12499918047731/12500000000000) (9999934438197/10000000000000) (45263668321/12500000000000) (362109346603/100000000000000) (49999344383997/50000000000000) (99998688768239/100000000000000) (24999344383997/25000000000000) (49998688768239/50000000000000) (362106972513/50000000000000) (362106972549/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/1048576) = (3797/524288) by norm_num] at h3
  have h4 := trig_dbl (3797/524288) (24999344383997/25000000000000) (49998688768239/50000000000000) (362106972513/50000000000000) (362106972549/50000000000000) (99994755140749/100000000000000) (9999475514173/10000000000000) (49994755140749/50000000000000) (4999475514173/5000000000000) (1448389905551/100000000000000) (1448389905703/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/524288) = (3797/262144) by norm_num] at h4
  have h5 := trig_dbl (3797/262144) (49994755140749/50000000000000) (4999475514173/5000000000000) (1448389905551/100000000000000) (1448389905703/100000000000000) (99979021663337/100000000000000) (49989510833631/50000000000000) (49979021663337/50000000000000) (24989510833631/25000000000000) (1448237973527/50000000000000) (579295189483/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/262144) = (3797/131072) by norm_num] at h5
  have h6 := trig_dbl (3797/131072) (49979021663337/50000000000000) (24989510833631/25000000000000) (1448237973527/50000000000000) (579295189483/20000000000000) (24979026064243/25000000000000) (49958052136333/50000000000000) (12479026064243/12500000000000) (24958052136333/25000000000000) (1158104272841/20000000000000) (5790521365383/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/131072) = (3797/65536) by norm_num] at h6
  have h7 := trig_dbl (3797/65536) (12479026064243/12500000000000) (24958052136333/25000000000000) (1158104272841/20000000000000) (5790521365383/100000000000000) (19932939713543/20000000000000) (99664698630387/100000000000000) (9932939713543/10000000000000) (49664698630387/50000000000000) (2312322144943/20000000000000) (11561610730703/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/65536) = (3797/32768) by norm_num] at h7
  have h8 := trig_dbl (3797/32768) (9932939713543/10000000000000) (49664698630387/50000000000000) (2312322144943/20000000000000) (11561610730703/100000000000000) (98663291352879/100000000000000) (98663291601887/100000000000000) (48663291352879/50000000000000) (48663291601887/50000000000000) (22968156464009/100000000000000) (22968156504889/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/32768) = (3797/16384) by norm_num] at h8
  have h9 := trig_dbl (3797/16384) (48663291352879/50000000000000) (48663291601887/50000000000000) (22968156464009/100000000000000) (22968156504889/100000000000000) (94724637011807/100000000000000) (23681159495303/25000000000000) (44724637011807/50000000000000) (11181159495303/12500000000000) (44708243593863/100000000000000) (174641577743/390625000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/16384) = (3797/8192) by norm_num] at h9
  have h10 := trig_dbl (3797/8192) (44724637011807/50000000000000) (11181159495303/12500000000000) (44708243593863/100000000000000) (174641577743/390625000000) (16002345246703/20000000000000) (80011729702019/100000000000000) (6002345246703/10000000000000) (30011729702019/50000000000000) (39991199323419/50000000000000) (999780011651/1250000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/8192) = (3797/4096) by norm_num] at h10
  exact h10

theorem cs_6 : ((37759782089471/50000000000000) ≤ Real.cos (183/256) ∧ Real.cos (183/256) ≤ (755195677029/1000000000000)) ∧ ((6554994178453/10000000000000) ≤ Real.sin (183/256) ∧ Real.sin (183/256) ≤ (65549942658957/100000000000000)) := by
  have h0 := trig_base (183/262144) (12499996954193/12500000000000) (99999975633547/100000000000000) (69808954289/100000000000000) (69808954293/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (183/262144) (12499996954193/12500000000000) (99999975633547/100000000000000) (69808954289/100000000000000) (69808954293/100000000000000) (99999951267093/100000000000000) (999999512671/1000000000000) (49999951267093/50000000000000) (499999512671/500000000000) (69808937279/50000000000000) (139617874567/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/262144) = (183/131072) by norm_num] at h1
  have h2 := trig_dbl (183/131072) (49999951267093/50000000000000) (499999512671/500000000000) (69808937279/50000000000000) (139617874567/100000000000000) (49999902534233/50000000000000) (19999961013699/20000000000000) (24999902534233/25000000000000) (9999961013699/10000000000000) (69808869239/25000000000000) (11169419079/4000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/131072) = (183/65536) by norm_num] at h2
  have h3 := trig_dbl (183/65536) (24999902534233/25000000000000) (9999961013699/10000000000000) (69808869239/25000000000000) (11169419079/4000000000000) (99999220275383/100000000000000) (199998440551/200000000000) (49999220275383/50000000000000) (99998440551/100000000000) (1745214927/312500000000) (558468776679/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/65536) = (183/32768) by norm_num] at h3
  have h4 := trig_dbl (183/32768) (49999220275383/50000000000000) (99998440551/100000000000) (1745214927/312500000000) (558468776679/100000000000000) (1999937622517/2000000000000) (99996881126319/100000000000000) (999937622517/1000000000000) (49996881126319/50000000000000) (223384027041/20000000000000) (1116920135287/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/32768) = (183/16384) by norm_num] at h4
  have h5 := trig_dbl (183/16384) (999937622517/1000000000000) (49996881126319/50000000000000) (223384027041/20000000000000) (1116920135287/100000000000000) (19997504978499/20000000000000) (99987524894371/100000000000000) (9997504978499/10000000000000) (49987524894371/50000000000000) (558425232269/25000000000000) (1116850464631/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/16384) = (183/8192) by norm_num] at h5
  have h6 := trig_dbl (183/8192) (9997504978499/10000000000000) (49987524894371/50000000000000) (558425232269/25000000000000) (1116850464631/50000000000000) (12493763224389/12500000000000) (19990021160523/20000000000000) (6243763224389/6250000000000) (9990021160523/10000000000000) (4466287231783/100000000000000) (4466287232323/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/8192) = (183/4096) by norm_num] at h6
  have h7 := trig_dbl (183/4096) (6243763224389/6250000000000) (9990021160523/10000000000000) (4466287231783/100000000000000) (4466287232323/100000000000000) (19960104551543/20000000000000) (49900261393849/50000000000000) (9960104551543/10000000000000) (24900261393849/25000000000000) (2230915197389/25000000000000) (8923660791977/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/4096) = (183/2048) by norm_num] at h7
  have h8 := trig_dbl (183/2048) (9960104551543/10000000000000) (24900261393849/25000000000000) (2230915197389/25000000000000) (8923660791977/100000000000000) (99203682677667/100000000000000) (49601841398561/50000000000000) (49203682677667/50000000000000) (24601841398561/25000000000000) (1111007430581/6250000000000) (8888059452411/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/2048) = (183/1024) by norm_num] at h8
  have h9 := trig_dbl (183/1024) (49203682677667/50000000000000) (24601841398561/25000000000000) (1111007430581/6250000000000) (8888059452411/50000000000000) (96840095561781/100000000000000) (12105012003999/12500000000000) (46840095561781/50000000000000) (5855012003999/6250000000000) (4373252565347/12500000000000) (546656572473/1562500000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/1024) = (183/512) by norm_num] at h9
  have h10 := trig_dbl (183/512) (46840095561781/50000000000000) (5855012003999/6250000000000) (4373252565347/12500000000000) (546656572473/1562500000000) (87759782089471/100000000000000) (1755195677029/2000000000000) (37759782089471/50000000000000) (755195677029/1000000000000) (6554994178453/10000000000000) (65549942658957/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/512) = (183/256) by norm_num] at h10
  exact h10

theorem cs_7 : ((10597332882549/25000000000000) ≤ Real.cos (4641/4096) ∧ Real.cos (4641/4096) ≤ (4238934047131/10000000000000)) ∧ ((11321401139363/12500000000000) ≤ Real.sin (4641/4096) ∧ Real.sin (4641/4096) ≤ (18114242565269/20000000000000)) := by
  have h0 := trig_base (4641/8388608) (12499998086963/12500000000000) (49999992347853/50000000000000) (55325028457/100000000000000) (55325028459/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (4641/8388608) (12499998086963/12500000000000) (49999992347853/50000000000000) (55325028457/100000000000000) (55325028459/100000000000000) (9999996939141/10000000000000) (19999993878283/20000000000000) (4999996939141/5000000000000) (9999993878283/10000000000000) (110650039979/100000000000000) (6915627499/6250000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4641/8388608) = (4641/4194304) by norm_num] at h1
  have h2 := trig_dbl (4641/4194304) (4999996939141/5000000000000) (9999993878283/10000000000000) (110650039979/100000000000000) (6915627499/6250000000000) (99999877565677/100000000000000) (49999938782849/50000000000000) (49999877565677/50000000000000) (24999938782849/25000000000000) (55324986121/25000000000000) (44259988899/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4641/4194304) = (4641/2097152) by norm_num] at h2
  have h3 := trig_dbl (4641/2097152) (49999877565677/50000000000000) (24999938782849/25000000000000) (55324986121/25000000000000) (44259988899/20000000000000) (99999510263307/100000000000000) (3124984695731/3125000000000) (49999510263307/50000000000000) (1562484695731/1562500000000) (442598805179/100000000000000) (221299402601/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4641/2097152) = (4641/1048576) by norm_num] at h3
  have h4 := trig_dbl (4641/1048576) (49999510263307/50000000000000) (1562484695731/1562500000000) (442598805179/100000000000000) (221299402601/50000000000000) (99998041062821/100000000000000) (49999020531581/50000000000000) (49998041062821/50000000000000) (24999020531581/25000000000000) (442594470041/50000000000000) (885188940131/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4641/1048576) = (4641/524288) by norm_num] at h4
  have h5 := trig_dbl (4641/524288) (49998041062821/50000000000000) (24999020531581/25000000000000) (442594470041/50000000000000) (885188940131/100000000000000) (99992164404781/100000000000000) (49996082203073/50000000000000) (49992164404781/50000000000000) (24996082203073/25000000000000) (885154259491/50000000000000) (885154259547/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4641/524288) = (4641/262144) by norm_num] at h5
  have h6 := trig_dbl (4641/262144) (49992164404781/50000000000000) (24996082203073/25000000000000) (885154259491/50000000000000) (885154259547/50000000000000) (49984330037493/50000000000000) (49984330040223/50000000000000) (24984330037493/25000000000000) (24984330040223/25000000000000) (28320497449/800000000000) (1770031090723/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4641/262144) = (4641/131072) by norm_num] at h6
  have h7 := trig_dbl (4641/131072) (24984330037493/25000000000000) (24984330040223/25000000000000) (28320497449/800000000000) (1770031090723/50000000000000) (99874679587579/100000000000000) (99874679609407/100000000000000) (49874679587579/50000000000000) (49874679609407/50000000000000) (7075686550917/100000000000000) (7075686552333/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4641/131072) = (4641/65536) by norm_num] at h7
  have h8 := trig_dbl (4641/65536) (49874679587579/50000000000000) (49874679609407/50000000000000) (7075686550917/100000000000000) (7075686552333/100000000000000) (49749673279273/50000000000000) (2487483666141/2500000000000) (24749673279273/25000000000000) (1237483666141/1250000000000) (2823180796713/20000000000000) (1764487999071/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4641/65536) = (4641/32768) by norm_num] at h8
  have h9 := trig_dbl (4641/32768) (24749673279273/25000000000000) (1237483666141/1250000000000) (2823180796713/20000000000000) (1764487999071/12500000000000) (98007412388921/100000000000000) (9800741273381/10000000000000) (48007412388921/50000000000000) (4800741273381/5000000000000) (5589824186157/20000000000000) (6987280249447/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4641/32768) = (4641/16384) by norm_num] at h9
  have h10 := trig_dbl (4641/16384) (48007412388921/50000000000000) (4800741273381/5000000000000) (5589824186157/20000000000000) (6987280249447/25000000000000) (92188465771197/100000000000000) (2880889596743/3125000000000) (42188465771197/50000000000000) (1318389596743/1562500000000) (41930155451/78125000000) (53670599491521/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4641/16384) = (4641/8192) by norm_num] at h10
  have h11 := trig_dbl (4641/8192) (42188465771197/50000000000000) (1318389596743/1562500000000) (41930155451/78125000000) (53670599491521/100000000000000) (35597332882549/50000000000000) (14238934047131/20000000000000) (10597332882549/25000000000000) (4238934047131/10000000000000) (11321401139363/12500000000000) (18114242565269/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4641/8192) = (4641/4096) by norm_num] at h11
  exact h11

theorem cs_8 : ((33196786446571/50000000000000) ≤ Real.cos (865/1024) ∧ Real.cos (865/1024) ≤ (33196789541029/50000000000000)) ∧ ((74778957974629/100000000000000) ≤ Real.sin (865/1024) ∧ Real.sin (865/1024) ≤ (37389479906219/50000000000000)) := by
  have h0 := trig_base (865/1048576) (99999965974663/100000000000000) (99999965974669/100000000000000) (8249281901/10000000000000) (10311602377/12500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (865/1048576) (99999965974663/100000000000000) (99999965974669/100000000000000) (8249281901/10000000000000) (10311602377/12500000000000) (99999931949337/100000000000000) (1999998638987/2000000000000) (49999931949337/50000000000000) (999998638987/1000000000000) (164985581883/100000000000000) (20623197737/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/1048576) = (865/524288) by norm_num] at h1
  have h2 := trig_dbl (865/524288) (49999931949337/50000000000000) (999998638987/1000000000000) (164985581883/100000000000000) (20623197737/12500000000000) (99999727797533/100000000000000) (49999863898793/50000000000000) (49999727797533/50000000000000) (24999863898793/25000000000000) (32997071467/10000000000000) (329970714697/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/524288) = (865/262144) by norm_num] at h2
  have h3 := trig_dbl (865/262144) (49999727797533/50000000000000) (24999863898793/25000000000000) (32997071467/10000000000000) (329970714697/100000000000000) (19999782238619/20000000000000) (24999727798327/25000000000000) (9999782238619/10000000000000) (12499727798327/12500000000000) (329968918293/50000000000000) (659937836641/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/262144) = (865/131072) by norm_num] at h3
  have h4 := trig_dbl (865/131072) (9999782238619/10000000000000) (12499727798327/12500000000000) (329968918293/50000000000000) (659937836641/100000000000000) (499978224099/500000000000) (99995644820653/100000000000000) (249978224099/250000000000) (49995644820653/50000000000000) (1319846931377/100000000000000) (1319846931493/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/131072) = (865/65536) by norm_num] at h4
  have h5 := trig_dbl (865/65536) (249978224099/250000000000) (49995644820653/50000000000000) (1319846931377/100000000000000) (1319846931493/100000000000000) (99982580037903/100000000000000) (24995645010329/25000000000000) (49982580037903/50000000000000) (12495645010329/12500000000000) (527892787181/20000000000000) (2639463936183/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/65536) = (865/32768) by norm_num] at h5
  have h6 := trig_dbl (865/32768) (49982580037903/50000000000000) (12495645010329/12500000000000) (527892787181/20000000000000) (2639463936183/100000000000000) (19986066457963/20000000000000) (99930332303463/100000000000000) (9986066457963/10000000000000) (49930332303463/50000000000000) (5277088697341/100000000000000) (2638544349129/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/32768) = (865/16384) by norm_num] at h6
  have h7 := trig_dbl (865/16384) (9986066457963/10000000000000) (49930332303463/50000000000000) (5277088697341/100000000000000) (2638544349129/50000000000000) (99721523302853/100000000000000) (9972152335737/10000000000000) (49721523302853/50000000000000) (4972152335737/5000000000000) (5269735843621/50000000000000) (2107894338391/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/16384) = (865/8192) by norm_num] at h7
  have h8 := trig_dbl (865/8192) (49721523302853/50000000000000) (4972152335737/5000000000000) (5269735843621/50000000000000) (2107894338391/20000000000000) (49444597591123/50000000000000) (988891953991/1000000000000) (24444597591123/25000000000000) (488891953991/500000000000) (10480771741939/50000000000000) (5240385879059/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/8192) = (865/4096) by norm_num] at h8
  have h9 := trig_dbl (865/4096) (24444597591123/25000000000000) (488891953991/500000000000) (10480771741939/50000000000000) (5240385879059/25000000000000) (95606136222709/100000000000000) (11950767133857/12500000000000) (45606136222709/50000000000000) (5700767133857/6250000000000) (40991719628177/100000000000000) (32024781151/78125000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/4096) = (865/2048) by norm_num] at h9
  have h10 := trig_dbl (865/2048) (45606136222709/50000000000000) (5700767133857/6250000000000) (40991719628177/100000000000000) (32024781151/78125000000) (83196786446571/100000000000000) (83196789541029/100000000000000) (33196786446571/50000000000000) (33196789541029/50000000000000) (74778957974629/100000000000000) (37389479906219/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/2048) = (865/1024) by norm_num] at h10
  exact h10

theorem cs_9 : ((5746383653537/25000000000000) ≤ Real.cos (1371/1024) ∧ Real.cos (1371/1024) ≤ (5746386448317/25000000000000)) ∧ ((24330618426259/25000000000000) ≤ Real.sin (1371/1024) ∧ Real.sin (1371/1024) ≤ (97322479418861/100000000000000)) := by
  have h0 := trig_base (1371/2097152) (49999989315477/50000000000000) (99999978630957/100000000000000) (16343592433/25000000000000) (32687184867/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1371/2097152) (49999989315477/50000000000000) (99999978630957/100000000000000) (16343592433/25000000000000) (32687184867/50000000000000) (12499994657739/12500000000000) (99999957261919/100000000000000) (6249994657739/6250000000000) (49999957261919/50000000000000) (32687177881/25000000000000) (130748711529/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1371/2097152) = (1371/1048576) by norm_num] at h1
  have h2 := trig_dbl (1371/1048576) (6249994657739/6250000000000) (49999957261919/50000000000000) (32687177881/25000000000000) (130748711529/100000000000000) (99999829047721/100000000000000) (399999316191/400000000000) (49999829047721/50000000000000) (199999316191/200000000000) (26149719953/10000000000000) (261497199541/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1371/1048576) = (1371/524288) by norm_num] at h2
  have h3 := trig_dbl (1371/524288) (49999829047721/50000000000000) (199999316191/200000000000) (26149719953/10000000000000) (261497199541/100000000000000) (24999829048013/25000000000000) (99999316192169/100000000000000) (12499829048013/12500000000000) (49999316192169/50000000000000) (261496305459/50000000000000) (522992610941/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1371/524288) = (1371/262144) by norm_num] at h3
  have h4 := trig_dbl (1371/262144) (12499829048013/12500000000000) (49999316192169/50000000000000) (261496305459/50000000000000) (522992610941/100000000000000) (99997264786911/100000000000000) (4999863239369/5000000000000) (49997264786911/50000000000000) (2499863239369/2500000000000) (41838836671/4000000000000) (41838836673/4000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1371/262144) = (1371/131072) by norm_num] at h4
  have h5 := trig_dbl (1371/131072) (49997264786911/50000000000000) (2499863239369/2500000000000) (41838836671/4000000000000) (41838836673/4000000000000) (99989059446899/100000000000000) (12498632431097/12500000000000) (49989059446899/50000000000000) (6248632431097/6250000000000) (261478424427/12500000000000) (130739212221/6250000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1371/131072) = (1371/65536) by norm_num] at h5
  have h6 := trig_dbl (1371/65536) (49989059446899/50000000000000) (6248632431097/6250000000000) (261478424427/12500000000000) (130739212221/6250000000000) (1561816290241/1562500000000) (99956242582931/100000000000000) (780566290241/781250000000) (49956242582931/50000000000000) (1045684840221/25000000000000) (2091369680641/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1371/65536) = (1371/32768) by norm_num] at h6
  have h7 := trig_dbl (1371/32768) (780566290241/781250000000) (49956242582931/50000000000000) (1045684840221/25000000000000) (2091369680641/50000000000000) (12478130861273/12500000000000) (49912523460093/50000000000000) (6228130861273/6250000000000) (24912523460093/25000000000000) (8358157685683/100000000000000) (1044769710967/12500000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1371/32768) = (1371/16384) by norm_num] at h7
  have h8 := trig_dbl (1371/16384) (6228130861273/6250000000000) (24912523460093/25000000000000) (8358157685683/100000000000000) (1044769710967/12500000000000) (99301411904361/100000000000000) (1986028240479/2000000000000) (49301411904361/50000000000000) (986028240479/1000000000000) (4164455986047/25000000000000) (16657823958311/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1371/16384) = (1371/8192) by norm_num] at h8
  have h9 := trig_dbl (1371/8192) (49301411904361/50000000000000) (986028240479/1000000000000) (4164455986047/25000000000000) (16657823958311/100000000000000) (48612584315269/50000000000000) (24306292275553/25000000000000) (23612584315269/25000000000000) (11806292275553/12500000000000) (32850169588109/100000000000000) (6570033939129/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1371/8192) = (1371/4096) by norm_num] at h9
  have h10 := trig_dbl (1371/4096) (23612584315269/25000000000000) (11806292275553/12500000000000) (32850169588109/100000000000000) (6570033939129/20000000000000) (8920866208731/10000000000000) (89208663869301/100000000000000) (3920866208731/5000000000000) (39208663869301/50000000000000) (7756773991701/12500000000000) (3878387047283/6250000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1371/4096) = (1371/2048) by norm_num] at h10
  have h11 := trig_dbl (1371/2048) (3920866208731/5000000000000) (39208663869301/50000000000000) (7756773991701/12500000000000) (3878387047283/6250000000000) (30746383653537/50000000000000) (30746386448317/50000000000000) (5746383653537/25000000000000) (5746386448317/25000000000000) (24330618426259/25000000000000) (97322479418861/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1371/2048) = (1371/1024) by norm_num] at h11
  exact h11

theorem cs_10 : ((7016115158827/12500000000000) ≤ Real.cos (3993/4096) ∧ Real.cos (3993/4096) ≤ (28064465382967/50000000000000)) ∧ ((82761964900557/100000000000000) ≤ Real.sin (3993/4096) ∧ Real.sin (3993/4096) ≤ (82761968210609/100000000000000)) := by
  have h0 := trig_base (3993/4194304) (49999977342141/50000000000000) (24999988671073/25000000000000) (380802097/400000000000) (4760026213/5000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (3993/4194304) (49999977342141/50000000000000) (24999988671073/25000000000000) (380802097/400000000000) (4760026213/5000000000000) (12499988671073/12500000000000) (19999981873721/20000000000000) (6249988671073/6250000000000) (9999981873721/10000000000000) (95200481109/50000000000000) (190400962239/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3993/4194304) = (3993/2097152) by norm_num] at h1
  have h2 := trig_dbl (3993/2097152) (6249988671073/6250000000000) (9999981873721/10000000000000) (95200481109/50000000000000) (190400962239/100000000000000) (12499954684333/12500000000000) (99999637474749/100000000000000) (6249954684333/6250000000000) (49999637474749/50000000000000) (380801234183/100000000000000) (190400617113/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3993/2097152) = (3993/1048576) by norm_num] at h2
  have h3 := trig_dbl (3993/1048576) (6249954684333/6250000000000) (49999637474749/50000000000000) (380801234183/100000000000000) (190400617113/50000000000000) (12499818737989/12500000000000) (99998549904253/100000000000000) (6249818737989/6250000000000) (49998549904253/50000000000000) (380798473181/50000000000000) (15231938929/2000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3993/1048576) = (3993/524288) by norm_num] at h3
  have h4 := trig_dbl (3993/524288) (6249818737989/6250000000000) (49998549904253/50000000000000) (380798473181/50000000000000) (15231938929/2000000000000) (99994199699759/100000000000000) (24998549925281/25000000000000) (49994199699759/50000000000000) (12498549925281/12500000000000) (1523149717173/100000000000000) (1523149717361/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3993/524288) = (3993/262144) by norm_num] at h4
  have h5 := trig_dbl (3993/262144) (49994199699759/50000000000000) (12498549925281/12500000000000) (1523149717173/100000000000000) (1523149717361/100000000000000) (3999072005791/4000000000000) (19995360030047/20000000000000) (1999072005791/2000000000000) (9995360030047/10000000000000) (3045946045319/100000000000000) (3045946045779/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3993/262144) = (3993/131072) by norm_num] at h5
  have h6 := trig_dbl (3993/131072) (1999072005791/2000000000000) (9995360030047/10000000000000) (3045946045319/100000000000000) (3045946045779/100000000000000) (99907222108431/100000000000000) (49953611065131/50000000000000) (49907222108431/50000000000000) (24953611065131/25000000000000) (6089065470347/100000000000000) (1522266367983/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3993/131072) = (3993/65536) by norm_num] at h6
  have h7 := trig_dbl (3993/65536) (49907222108431/50000000000000) (24953611065131/25000000000000) (6089065470347/100000000000000) (1522266367983/25000000000000) (9962923274321/10000000000000) (99629232830373/100000000000000) (4962923274321/5000000000000) (49629232830373/50000000000000) (2431106742891/20000000000000) (12155533722937/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3993/65536) = (3993/32768) by norm_num] at h7
  have h8 := trig_dbl (3993/32768) (4962923274321/5000000000000) (49629232830373/50000000000000) (2431106742891/20000000000000) (12155533722937/100000000000000) (24630607426797/25000000000000) (19704486010651/20000000000000) (12130607426797/12500000000000) (9704486010651/10000000000000) (3016349059163/12500000000000) (6032698133131/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3993/32768) = (3993/16384) by norm_num] at h8
  have h9 := trig_dbl (3993/16384) (12130607426797/12500000000000) (9704486010651/10000000000000) (3016349059163/12500000000000) (6032698133131/25000000000000) (2354426184689/2500000000000) (94177048730921/100000000000000) (1104426184689/1250000000000) (44177048730921/50000000000000) (9367077452517/20000000000000) (46835387711561/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3993/16384) = (3993/8192) by norm_num] at h9
  have h10 := trig_dbl (3993/8192) (1104426184689/1250000000000) (44177048730921/50000000000000) (9367077452517/20000000000000) (46835387711561/100000000000000) (19516115158827/25000000000000) (78064465382967/100000000000000) (7016115158827/12500000000000) (28064465382967/50000000000000) (82761964900557/100000000000000) (82761968210609/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3993/8192) = (3993/4096) by norm_num] at h10
  exact h10

theorem cs_11 : ((258714628893/10000000000000) ≤ Real.cos (791/512) ∧ Real.cos (791/512) ≤ (1293579475519/50000000000000)) ∧ ((99966521169317/100000000000000) ≤ Real.sin (791/512) ∧ Real.sin (791/512) ≤ (24991632261009/25000000000000)) := by
  have h0 := trig_base (791/1048576) (2499999288683/2500000000000) (24999992886831/25000000000000) (75435631271/100000000000000) (3017425251/4000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (791/1048576) (2499999288683/2500000000000) (24999992886831/25000000000000) (75435631271/100000000000000) (3017425251/4000000000000) (12499992886831/12500000000000) (99999943094657/100000000000000) (6249992886831/6250000000000) (49999943094657/50000000000000) (30174243923/20000000000000) (18858902453/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/1048576) = (791/524288) by norm_num] at h1
  have h2 := trig_dbl (791/524288) (6249992886831/6250000000000) (49999943094657/50000000000000) (30174243923/20000000000000) (18858902453/12500000000000) (99999772378721/100000000000000) (49999886189379/50000000000000) (49999772378721/50000000000000) (24999886189379/25000000000000) (150871047907/50000000000000) (301742095833/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/524288) = (791/262144) by norm_num] at h2
  have h3 := trig_dbl (791/262144) (49999772378721/50000000000000) (24999886189379/25000000000000) (150871047907/50000000000000) (301742095833/100000000000000) (24999772379239/25000000000000) (19999817903421/20000000000000) (12499772379239/12500000000000) (9999817903421/10000000000000) (603481444311/100000000000000) (12069628887/2000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/262144) = (791/131072) by norm_num] at h3
  have h4 := trig_dbl (791/131072) (12499772379239/12500000000000) (9999817903421/10000000000000) (603481444311/100000000000000) (12069628887/2000000000000) (99996358100983/100000000000000) (4999817905079/5000000000000) (49996358100983/50000000000000) (2499817905079/2500000000000) (1206940910237/100000000000000) (1206940910319/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/131072) = (791/65536) by norm_num] at h4
  have h5 := trig_dbl (791/65536) (49996358100983/50000000000000) (2499817905079/2500000000000) (1206940910237/100000000000000) (1206940910319/100000000000000) (99985432934469/100000000000000) (99985432936857/100000000000000) (49985432934469/50000000000000) (49985432936857/50000000000000) (2413705998197/100000000000000) (2413705998391/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/65536) = (791/32768) by norm_num] at h5
  have h6 := trig_dbl (791/32768) (49985432934469/50000000000000) (49985432936857/50000000000000) (2413705998197/100000000000000) (2413705998391/100000000000000) (99941740225851/100000000000000) (49970870117701/50000000000000) (49941740225851/50000000000000) (24970870117701/25000000000000) (301625348241/6250000000000) (193040222899/4000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/32768) = (791/16384) by norm_num] at h6
  have h7 := trig_dbl (791/16384) (49941740225851/50000000000000) (24970870117701/25000000000000) (301625348241/6250000000000) (193040222899/4000000000000) (19953419334291/20000000000000) (19953419341923/20000000000000) (9953419334291/10000000000000) (9953419341923/10000000000000) (385630586557/4000000000000) (4820382333503/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/16384) = (791/8192) by norm_num] at h7
  have h8 := trig_dbl (791/8192) (9953419334291/10000000000000) (9953419341923/10000000000000) (385630586557/4000000000000) (4820382333503/50000000000000) (99070556444237/100000000000000) (99070556596167/100000000000000) (49070556444237/50000000000000) (49070556596167/50000000000000) (4797928670163/25000000000000) (9595857350751/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/8192) = (791/4096) by norm_num] at h8
  have h9 := trig_dbl (791/4096) (49070556444237/50000000000000) (49070556596167/50000000000000) (4797928670163/25000000000000) (9595857350751/50000000000000) (96316780389881/100000000000000) (48158390493153/50000000000000) (46316780389881/50000000000000) (23158390493153/25000000000000) (7533984947989/20000000000000) (18834962448751/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/4096) = (791/2048) by norm_num] at h9
  have h10 := trig_dbl (791/2048) (46316780389881/50000000000000) (23158390493153/25000000000000) (7533984947989/20000000000000) (18834962448751/50000000000000) (42904882913689/50000000000000) (42904884018669/50000000000000) (17904882913689/25000000000000) (17904884018669/25000000000000) (13957997051867/20000000000000) (8723748306241/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/2048) = (791/1024) by norm_num] at h10
  have h11 := trig_dbl (791/1024) (17904882913689/25000000000000) (17904884018669/25000000000000) (13957997051867/20000000000000) (8723748306241/12500000000000) (10258714628893/20000000000000) (51293579475519/100000000000000) (258714628893/10000000000000) (1293579475519/50000000000000) (99966521169317/100000000000000) (24991632261009/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/1024) = (791/512) by norm_num] at h11
  exact h11

theorem cs_12 : ((9951785937867/12500000000000) ≤ Real.cos (1331/2048) ∧ Real.cos (1331/2048) ≤ (39807145541417/50000000000000)) ∧ ((7563858197853/12500000000000) ≤ Real.sin (1331/2048) ∧ Real.sin (1331/2048) ≤ (60510866383947/100000000000000)) := by
  have h0 := trig_base (1331/2097152) (49999989929841/50000000000000) (19999995971937/20000000000000) (12693404299/20000000000000) (63467021497/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1331/2097152) (49999989929841/50000000000000) (19999995971937/20000000000000) (12693404299/20000000000000) (63467021497/100000000000000) (12499994964921/12500000000000) (159999935551/160000000000) (6249994964921/6250000000000) (79999935551/80000000000) (5077360697/4000000000000) (12693401743/10000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1331/2097152) = (1331/1048576) by norm_num] at h1
  have h2 := trig_dbl (1331/1048576) (6249994964921/6250000000000) (79999935551/80000000000) (5077360697/4000000000000) (12693401743/10000000000000) (3124994964923/3125000000000) (19999967775513/20000000000000) (1562494964923/1562500000000) (9999967775513/10000000000000) (25386783033/10000000000000) (253867830341/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1331/1048576) = (1331/524288) by norm_num] at h2
  have h3 := trig_dbl (1331/524288) (1562494964923/1562500000000) (9999967775513/10000000000000) (25386783033/10000000000000) (253867830341/100000000000000) (49999677755591/50000000000000) (99999355511299/100000000000000) (24999677755591/25000000000000) (49999355511299/50000000000000) (507734024507/100000000000000) (50773402453/10000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1331/524288) = (1331/262144) by norm_num] at h3
  have h4 := trig_dbl (1331/262144) (24999677755591/25000000000000) (49999355511299/50000000000000) (507734024507/100000000000000) (50773402453/10000000000000) (49998711030671/50000000000000) (99997422061811/100000000000000) (24998711030671/25000000000000) (49997422061811/50000000000000) (1015454959857/100000000000000) (1015454959907/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1331/262144) = (1331/131072) by norm_num] at h4
  have h5 := trig_dbl (1331/131072) (24998711030671/25000000000000) (49997422061811/50000000000000) (1015454959857/100000000000000) (1015454959907/100000000000000) (49994844255599/50000000000000) (3999587540523/4000000000000) (24994844255599/25000000000000) (1999587540523/2000000000000) (203080520849/10000000000000) (203080520861/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1331/131072) = (1331/65536) by norm_num] at h5
  have h6 := trig_dbl (1331/65536) (24994844255599/25000000000000) (1999587540523/2000000000000) (203080520849/10000000000000) (203080520861/10000000000000) (12494844787233/12500000000000) (99958758305371/100000000000000) (6244844787233/6250000000000) (49958758305371/50000000000000) (4060772791973/100000000000000) (2030386396183/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1331/65536) = (1331/32768) by norm_num] at h6
  have h7 := trig_dbl (1331/32768) (6244844787233/6250000000000) (49958758305371/50000000000000) (4060772791973/100000000000000) (2030386396183/50000000000000) (3993404049063/4000000000000) (4991755062829/5000000000000) (1993404049063/2000000000000) (2491755062829/2500000000000) (2028711664167/25000000000000) (4057423329337/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1331/32768) = (1331/16384) by norm_num] at h7
  have h8 := trig_dbl (1331/16384) (1993404049063/2000000000000) (2491755062829/2500000000000) (2028711664167/25000000000000) (4057423329337/50000000000000) (99341492570519/100000000000000) (3104421646567/3125000000000) (49341492570519/50000000000000) (1541921646567/1562500000000) (16176168182927/100000000000000) (8088084098333/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1331/16384) = (1331/8192) by norm_num] at h8
  have h9 := trig_dbl (1331/8192) (49341492570519/50000000000000) (1541921646567/1562500000000) (16176168182927/100000000000000) (8088084098333/50000000000000) (97383315563463/100000000000000) (48691658017831/50000000000000) (47383315563463/50000000000000) (23691658017831/25000000000000) (15963125644347/50000000000000) (15963125696607/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1331/8192) = (1331/4096) by norm_num] at h9
  have h10 := trig_dbl (1331/4096) (47383315563463/50000000000000) (23691658017831/25000000000000) (15963125644347/50000000000000) (15963125696607/50000000000000) (22451785937867/25000000000000) (89807145541417/100000000000000) (9951785937867/12500000000000) (39807145541417/50000000000000) (7563858197853/12500000000000) (60510866383947/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1331/4096) = (1331/2048) by norm_num] at h10
  exact h10

theorem cs_13 : ((25739683506697/50000000000000) ≤ Real.cos (4219/4096) ∧ Real.cos (4219/4096) ≤ (25739688161381/50000000000000)) ∧ ((42865702486649/50000000000000) ≤ Real.sin (4219/4096) ∧ Real.sin (4219/4096) ≤ (85731408426233/100000000000000)) := by
  have h0 := trig_base (4219/8388608) (49999993676183/50000000000000) (6249999209523/6250000000000) (2514719857/5000000000000) (25147198571/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (4219/8388608) (49999993676183/50000000000000) (6249999209523/6250000000000) (2514719857/5000000000000) (25147198571/50000000000000) (99999974704733/100000000000000) (49999987352369/50000000000000) (49999974704733/50000000000000) (24999987352369/25000000000000) (100588781557/100000000000000) (50294390781/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4219/8388608) = (4219/4194304) by norm_num] at h1
  have h2 := trig_dbl (4219/4194304) (49999974704733/50000000000000) (24999987352369/25000000000000) (100588781557/100000000000000) (50294390781/50000000000000) (99999898818957/100000000000000) (49999949409489/50000000000000) (49999898818957/50000000000000) (24999949409489/25000000000000) (201177461337/100000000000000) (50294365337/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4219/4194304) = (4219/2097152) by norm_num] at h2
  have h3 := trig_dbl (4219/2097152) (49999898818957/50000000000000) (24999949409489/25000000000000) (201177461337/100000000000000) (50294365337/25000000000000) (99999595276237/100000000000000) (49999797638161/50000000000000) (49999595276237/50000000000000) (24999797638161/25000000000000) (20117705423/5000000000000) (402354108483/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4219/2097152) = (4219/1048576) by norm_num] at h3
  have h4 := trig_dbl (4219/1048576) (49999595276237/50000000000000) (24999797638161/25000000000000) (20117705423/5000000000000) (402354108483/100000000000000) (199996762223/200000000000) (99998381111841/100000000000000) (99996762223/100000000000) (49998381111841/50000000000000) (804701703229/100000000000000) (804701703277/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4219/1048576) = (4219/524288) by norm_num] at h4
  have h5 := trig_dbl (4219/524288) (99996762223/100000000000) (49998381111841/50000000000000) (804701703229/100000000000000) (804701703277/100000000000000) (99993524550831/100000000000000) (24998381138049/25000000000000) (49993524550831/50000000000000) (12498381138049/12500000000000) (402337824391/25000000000000) (201168912209/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4219/524288) = (4219/262144) by norm_num] at h5
  have h6 := trig_dbl (4219/262144) (49993524550831/50000000000000) (12498381138049/12500000000000) (402337824391/25000000000000) (201168912209/12500000000000) (99974099880581/100000000000000) (99974099886041/100000000000000) (49974099880581/50000000000000) (49974099886041/50000000000000) (3218285744227/100000000000000) (3218285744531/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4219/262144) = (4219/131072) by norm_num] at h6
  have h7 := trig_dbl (4219/131072) (49974099880581/50000000000000) (49974099886041/50000000000000) (3218285744227/100000000000000) (3218285744531/100000000000000) (99896426354971/100000000000000) (99896426376801/100000000000000) (49896426354971/50000000000000) (49896426376801/50000000000000) (128664746581/2000000000000) (6433237330361/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4219/131072) = (4219/65536) by norm_num] at h7
  have h8 := trig_dbl (4219/65536) (49896426354971/50000000000000) (49896426376801/50000000000000) (128664746581/2000000000000) (6433237330361/100000000000000) (99586134519881/100000000000000) (99586134607021/100000000000000) (49586134519881/50000000000000) (49586134607021/50000000000000) (12839822104519/100000000000000) (6419911056377/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4219/65536) = (4219/32768) by norm_num] at h8
  have h9 := trig_dbl (4219/32768) (49586134519881/50000000000000) (49586134607021/50000000000000) (12839822104519/100000000000000) (6419911056377/50000000000000) (98351389464949/100000000000000) (157362223697/160000000000) (48351389464949/50000000000000) (77362223697/80000000000) (318338573043/1250000000000) (25467085904529/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4219/32768) = (4219/16384) by norm_num] at h9
  have h10 := trig_dbl (4219/16384) (48351389464949/50000000000000) (77362223697/80000000000) (318338573043/1250000000000) (25467085904529/100000000000000) (93514274527647/100000000000000) (93514275864761/100000000000000) (43514274527647/50000000000000) (43514275864761/50000000000000) (24627379723069/50000000000000) (49254759916423/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4219/16384) = (4219/8192) by norm_num] at h10
  have h11 := trig_dbl (4219/8192) (43514274527647/50000000000000) (43514275864761/50000000000000) (24627379723069/50000000000000) (49254759916423/100000000000000) (75739683506697/100000000000000) (75739688161381/100000000000000) (25739683506697/50000000000000) (25739688161381/50000000000000) (42865702486649/50000000000000) (85731408426233/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4219/8192) = (4219/4096) by norm_num] at h11
  exact h11

theorem cs_14 : ((383754871527/625000000000) ≤ Real.cos (1863/2048) ∧ Real.cos (1863/2048) ≤ (1535019683267/2500000000000)) ∧ ((78929989372331/100000000000000) ≤ Real.sin (1863/2048) ∧ Real.sin (1863/2048) ≤ (15785998382953/20000000000000)) := by
  have h0 := trig_base (1863/2097152) (99999960541921/100000000000000) (99999960541929/100000000000000) (17766950177/20000000000000) (88834750893/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1863/2097152) (99999960541921/100000000000000) (99999960541929/100000000000000) (17766950177/20000000000000) (88834750893/100000000000000) (99999921083857/100000000000000) (49999960541937/50000000000000) (49999921083857/50000000000000) (24999960541937/25000000000000) (35533886333/20000000000000) (88834715841/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1863/2097152) = (1863/1048576) by norm_num] at h1
  have h2 := trig_dbl (1863/1048576) (49999921083857/50000000000000) (24999960541937/25000000000000) (35533886333/20000000000000) (88834715841/50000000000000) (99999684335677/100000000000000) (49999842167873/50000000000000) (49999684335677/50000000000000) (24999842167873/25000000000000) (35533830249/10000000000000) (14213532101/4000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1863/1048576) = (1863/524288) by norm_num] at h2
  have h3 := trig_dbl (1863/524288) (49999684335677/50000000000000) (24999842167873/25000000000000) (35533830249/10000000000000) (14213532101/4000000000000) (99998737346693/100000000000000) (9999873734697/10000000000000) (49998737346693/50000000000000) (4999873734697/5000000000000) (28426884731/4000000000000) (355336059173/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1863/524288) = (1863/262144) by norm_num] at h3
  have h4 := trig_dbl (1863/262144) (49998737346693/50000000000000) (4999873734697/5000000000000) (28426884731/4000000000000) (355336059173/50000000000000) (99994949450543/100000000000000) (24998737362913/25000000000000) (49994949450543/50000000000000) (12498737362913/12500000000000) (1421308343249/100000000000000) (7106541717/500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1863/262144) = (1863/131072) by norm_num] at h4
  have h5 := trig_dbl (1863/131072) (49994949450543/50000000000000) (12498737362913/12500000000000) (1421308343249/100000000000000) (7106541717/500000000000) (99979798822493/100000000000000) (9997979882693/10000000000000) (49979798822493/50000000000000) (4997979882693/5000000000000) (1421164775487/50000000000000) (142116477567/5000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1863/131072) = (1863/65536) by norm_num] at h5
  have h6 := trig_dbl (1863/65536) (49979798822493/50000000000000) (4997979882693/5000000000000) (1421164775487/50000000000000) (142116477567/5000000000000) (49959605806737/50000000000000) (6244950726951/6250000000000) (24959605806737/25000000000000) (3119950726951/3125000000000) (1420590591449/25000000000000) (5682362367033/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1863/65536) = (1863/32768) by norm_num] at h6
  have h7 := trig_dbl (1863/32768) (24959605806737/25000000000000) (3119950726951/3125000000000) (1420590591449/25000000000000) (5682362367033/100000000000000) (99677107524431/100000000000000) (49838553797643/50000000000000) (49677107524431/50000000000000) (24838553797643/25000000000000) (1418295247013/12500000000000) (709147623913/6250000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1863/32768) = (1863/16384) by norm_num] at h7
  have h8 := trig_dbl (1863/16384) (49677107524431/50000000000000) (24838553797643/25000000000000) (1418295247013/12500000000000) (709147623913/6250000000000) (19742520095951/20000000000000) (19742520152269/20000000000000) (9742520095951/10000000000000) (9742520152269/10000000000000) (22546177755921/100000000000000) (5636544450251/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1863/16384) = (1863/8192) by norm_num] at h8
  have h9 := trig_dbl (1863/8192) (9742520095951/10000000000000) (9742520152269/10000000000000) (22546177755921/100000000000000) (5636544450251/25000000000000) (94916697820009/100000000000000) (11864587364671/12500000000000) (44916697820009/50000000000000) (5614587364671/6250000000000) (10982829493697/25000000000000) (8786263663317/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1863/8192) = (1863/4096) by norm_num] at h9
  have h10 := trig_dbl (1863/4096) (44916697820009/50000000000000) (5614587364671/6250000000000) (10982829493697/25000000000000) (8786263663317/20000000000000) (1008754871527/1250000000000) (4035019683267/5000000000000) (383754871527/625000000000) (1535019683267/2500000000000) (78929989372331/100000000000000) (15785998382953/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1863/4096) = (1863/2048) by norm_num] at h10
  exact h10

theorem cs_15 : ((3213626363123/25000000000000) ≤ Real.cos (2953/2048) ∧ Real.cos (2953/2048) ≤ (1606814503811/12500000000000)) ∧ ((99170361964819/100000000000000) ≤ Real.sin (2953/2048) ∧ Real.sin (2953/2048) ≤ (99170367936863/100000000000000)) := by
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
  exact h11

theorem cs_16 : ((48319373200743/50000000000000) ≤ Real.cos (1065/4096) ∧ Real.cos (1065/4096) ≤ (24159686708391/25000000000000)) ∧ ((25708998896953/100000000000000) ≤ Real.sin (1065/4096) ∧ Real.sin (1065/4096) ≤ (25708998936079/100000000000000)) := by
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

theorem cs_17 : ((45818785830807/50000000000000) ≤ Real.cos (1687/4096) ∧ Real.cos (1687/4096) ≤ (11454696638197/12500000000000)) ∧ ((10007981931737/25000000000000) ≤ Real.sin (1687/4096) ∧ Real.sin (1687/4096) ≤ (8006385586181/20000000000000)) := by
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

theorem cs_18 : ((1404281040033/3125000000000) ≤ Real.cos (4525/4096) ∧ Real.cos (4525/4096) ≤ (11234250581863/25000000000000)) ∧ ((17866914186579/20000000000000) ≤ Real.sin (4525/4096) ∧ Real.sin (4525/4096) ≤ (89334574576321/100000000000000)) := by
  have h0 := trig_base (4525/8388608) (12499998181399/12500000000000) (49999992725597/50000000000000) (10788440181/20000000000000) (53942200907/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (4525/8388608) (12499998181399/12500000000000) (49999992725597/50000000000000) (10788440181/20000000000000) (53942200907/100000000000000) (49999985451193/50000000000000) (99999970902391/100000000000000) (24999985451193/25000000000000) (49999970902391/50000000000000) (53942193057/50000000000000) (107884386119/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/8388608) = (4525/4194304) by norm_num] at h1
  have h2 := trig_dbl (4525/4194304) (24999985451193/25000000000000) (49999970902391/50000000000000) (53942193057/50000000000000) (107884386119/100000000000000) (99999883609577/100000000000000) (49999941804799/50000000000000) (49999883609577/50000000000000) (24999941804799/25000000000000) (10788432333/5000000000000) (215768646671/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/4194304) = (4525/2097152) by norm_num] at h2
  have h3 := trig_dbl (4525/2097152) (49999883609577/50000000000000) (24999941804799/25000000000000) (10788432333/5000000000000) (215768646671/100000000000000) (99999534438849/100000000000000) (49999767219467/50000000000000) (49999534438849/50000000000000) (24999767219467/25000000000000) (431536288783/100000000000000) (431536288807/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/2097152) = (4525/1048576) by norm_num] at h3
  have h4 := trig_dbl (4525/1048576) (49999534438849/50000000000000) (24999767219467/25000000000000) (431536288783/100000000000000) (431536288807/100000000000000) (19999627552813/20000000000000) (49999068882203/50000000000000) (9999627552813/10000000000000) (24999068882203/25000000000000) (107883067663/12500000000000) (172612908271/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/1048576) = (4525/524288) by norm_num] at h4
  have h5 := trig_dbl (4525/524288) (9999627552813/10000000000000) (24999068882203/25000000000000) (107883067663/12500000000000) (172612908271/20000000000000) (3124767224843/3125000000000) (99992551196341/100000000000000) (1562267224843/1562500000000) (49992551196341/50000000000000) (345212958683/20000000000000) (172606479353/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/524288) = (4525/262144) by norm_num] at h5
  have h6 := trig_dbl (4525/262144) (1562267224843/1562500000000) (49992551196341/50000000000000) (345212958683/20000000000000) (172606479353/10000000000000) (99970206999291/100000000000000) (6248137937797/6250000000000) (49970206999291/50000000000000) (3123137937797/3125000000000) (138064612081/4000000000000) (3451615302351/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/262144) = (4525/131072) by norm_num] at h6
  have h7 := trig_dbl (4525/131072) (49970206999291/50000000000000) (3123137937797/3125000000000) (138064612081/4000000000000) (3451615302351/100000000000000) (99880863502079/100000000000000) (99880863523911/100000000000000) (49880863502079/50000000000000) (49880863523911/50000000000000) (1724779311241/25000000000000) (689911724637/10000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/131072) = (4525/65536) by norm_num] at h7
  have h8 := trig_dbl (4525/65536) (49880863502079/50000000000000) (49880863523911/50000000000000) (1724779311241/25000000000000) (689911724637/10000000000000) (99524021748521/100000000000000) (49762010917821/50000000000000) (49524021748521/50000000000000) (24762010917821/25000000000000) (2753071404647/20000000000000) (6882678516033/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/65536) = (4525/32768) by norm_num] at h8
  have h9 := trig_dbl (4525/32768) (49524021748521/50000000000000) (24762010917821/25000000000000) (2753071404647/20000000000000) (6882678516033/50000000000000) (98105149205919/100000000000000) (49052574775543/50000000000000) (48105149205919/50000000000000) (24052574775543/25000000000000) (27268633623793/100000000000000) (13634316844629/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/32768) = (4525/16384) by norm_num] at h9
  have h10 := trig_dbl (4525/16384) (48105149205919/50000000000000) (24052574775543/25000000000000) (27268633623793/100000000000000) (13634316844629/50000000000000) (92564215204949/100000000000000) (46282108266647/50000000000000) (42564215204949/50000000000000) (21282108266647/25000000000000) (13117616891141/25000000000000) (26235234033511/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/16384) = (4525/8192) by norm_num] at h10
  have h11 := trig_dbl (4525/8192) (42564215204949/50000000000000) (21282108266647/25000000000000) (13117616891141/25000000000000) (26235234033511/50000000000000) (4529281040033/6250000000000) (36234250581863/50000000000000) (1404281040033/3125000000000) (11234250581863/25000000000000) (17866914186579/20000000000000) (89334574576321/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/8192) = (4525/4096) by norm_num] at h11
  exact h11

theorem cs_19 : ((-8960351628453/50000000000000) ≤ Real.cos (1793/1024) ∧ Real.cos (1793/1024) ≤ (-448017129799/2500000000000)) ∧ ((12297641313519/12500000000000) ≤ Real.sin (1793/1024) ∧ Real.sin (1793/1024) ≤ (98381144123771/100000000000000)) := by
  have h0 := trig_base (1793/2097152) (19999992690279/20000000000000) (49999981725701/50000000000000) (85496892047/100000000000000) (85496892053/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1793/2097152) (19999992690279/20000000000000) (49999981725701/50000000000000) (85496892047/100000000000000) (85496892053/100000000000000) (99999926902803/100000000000000) (49999963451409/50000000000000) (49999926902803/50000000000000) (24999963451409/25000000000000) (85496860799/50000000000000) (170993721611/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1793/2097152) = (1793/1048576) by norm_num] at h1
  have h2 := trig_dbl (1793/1048576) (49999926902803/50000000000000) (24999963451409/25000000000000) (85496860799/50000000000000) (170993721611/100000000000000) (3999988304457/4000000000000) (49999853805743/50000000000000) (1999988304457/2000000000000) (24999853805743/25000000000000) (341986943229/100000000000000) (42748367907/12500000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1793/1048576) = (1793/524288) by norm_num] at h2
  have h3 := trig_dbl (1793/524288) (1999988304457/2000000000000) (24999853805743/25000000000000) (341986943229/100000000000000) (42748367907/12500000000000) (99998830449119/100000000000000) (24999707612341/25000000000000) (49998830449119/50000000000000) (12499707612341/12500000000000) (136793977347/20000000000000) (68396988679/10000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1793/524288) = (1793/262144) by norm_num] at h3
  have h4 := trig_dbl (1793/262144) (49998830449119/50000000000000) (12499707612341/12500000000000) (136793977347/20000000000000) (68396988679/10000000000000) (99995321851189/100000000000000) (9999532185217/10000000000000) (49995321851189/50000000000000) (4999532185217/5000000000000) (683953887983/50000000000000) (341976944021/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1793/262144) = (1793/131072) by norm_num] at h4
  have h5 := trig_dbl (1793/131072) (49995321851189/50000000000000) (4999532185217/5000000000000) (683953887983/50000000000000) (341976944021/25000000000000) (99981288280159/100000000000000) (99981288284083/100000000000000) (49981288280159/50000000000000) (49981288284083/50000000000000) (1367779790443/50000000000000) (2735559581177/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1793/131072) = (1793/65536) by norm_num] at h5
  have h6 := trig_dbl (1793/65536) (49981288280159/50000000000000) (49981288284083/50000000000000) (1367779790443/50000000000000) (2735559581177/100000000000000) (49962583562887/50000000000000) (19985033428293/20000000000000) (24962583562887/25000000000000) (9985033428293/10000000000000) (683633960099/12500000000000) (1367267920451/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1793/65536) = (1793/32768) by norm_num] at h6
  have h7 := trig_dbl (1793/32768) (24962583562887/25000000000000) (9985033428293/10000000000000) (683633960099/12500000000000) (1367267920451/25000000000000) (49850446250729/50000000000000) (99700892564129/100000000000000) (24850446250729/25000000000000) (49700892564129/50000000000000) (2184354541491/20000000000000) (10921772712909/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1793/32768) = (1793/16384) by norm_num] at h7
  have h8 := trig_dbl (1793/16384) (24850446250729/25000000000000) (49700892564129/50000000000000) (2184354541491/20000000000000) (10921772712909/100000000000000) (98807148617659/100000000000000) (24701787216711/25000000000000) (48807148617659/50000000000000) (12201787216711/12500000000000) (21712874050343/100000000000000) (10856437044283/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1793/16384) = (1793/8192) by norm_num] at h8
  have h9 := trig_dbl (1793/8192) (48807148617659/50000000000000) (12201787216711/12500000000000) (21712874050343/100000000000000) (10856437044283/50000000000000) (1905710204949/2000000000000) (95285511220411/100000000000000) (905710204949/1000000000000) (45285511220411/50000000000000) (2649358676729/6250000000000) (10597434779677/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1793/8192) = (1793/4096) by norm_num] at h9
  have h10 := trig_dbl (1793/4096) (905710204949/1000000000000) (45285511220411/50000000000000) (2649358676729/6250000000000) (10597434779677/25000000000000) (656248780279/800000000000) (82031101059759/100000000000000) (256248780279/400000000000) (32031101059759/50000000000000) (19196409520669/25000000000000) (38392820129811/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1793/4096) = (1793/2048) by norm_num] at h10
  have h11 := trig_dbl (1793/2048) (256248780279/400000000000) (32031101059759/50000000000000) (19196409520669/25000000000000) (38392820129811/50000000000000) (41039648371547/100000000000000) (2051982870201/5000000000000) (-8960351628453/50000000000000) (-448017129799/2500000000000) (12297641313519/12500000000000) (98381144123771/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1793/2048) = (1793/1024) by norm_num] at h11
  exact h11

theorem cs_20 : ((16494032009921/50000000000000) ≤ Real.cos (5057/4096) ∧ Real.cos (5057/4096) ≤ (8247018143169/25000000000000)) ∧ ((94402261052697/100000000000000) ≤ Real.sin (5057/4096) ∧ Real.sin (5057/4096) ≤ (94402264997647/100000000000000)) := by
  have h0 := trig_base (5057/8388608) (99999981829113/100000000000000) (19999996365823/20000000000000) (60284134073/100000000000000) (15071033519/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (5057/8388608) (99999981829113/100000000000000) (19999996365823/20000000000000) (60284134073/100000000000000) (15071033519/25000000000000) (99999963658229/100000000000000) (49999981829117/50000000000000) (49999963658229/50000000000000) (24999981829117/25000000000000) (120568246237/100000000000000) (30142061561/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/8388608) = (5057/4194304) by norm_num] at h1
  have h2 := trig_dbl (5057/4194304) (49999963658229/50000000000000) (24999981829117/25000000000000) (120568246237/100000000000000) (30142061561/25000000000000) (12499981829121/12500000000000) (99999854632989/100000000000000) (6249981829121/6250000000000) (49999854632989/50000000000000) (241136317207/100000000000000) (120568158611/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/4194304) = (5057/2097152) by norm_num] at h2
  have h3 := trig_dbl (5057/2097152) (6249981829121/6250000000000) (49999854632989/50000000000000) (241136317207/100000000000000) (120568158611/50000000000000) (99999418532717/100000000000000) (49999709266401/50000000000000) (49999418532717/50000000000000) (24999709266401/25000000000000) (482271232283/100000000000000) (241135616157/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/2097152) = (5057/1048576) by norm_num] at h3
  have h4 := trig_dbl (5057/1048576) (49999418532717/50000000000000) (24999709266401/25000000000000) (482271232283/100000000000000) (241135616157/50000000000000) (12499709268049/12500000000000) (99997674144733/100000000000000) (6249709268049/6250000000000) (49997674144733/50000000000000) (60283202973/6250000000000) (60283202977/6250000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/1048576) = (5057/524288) by norm_num] at h4
  have h5 := trig_dbl (5057/524288) (6249709268049/6250000000000) (49997674144733/50000000000000) (60283202973/6250000000000) (60283202977/6250000000000) (3124709274811/3125000000000) (99990696795317/100000000000000) (1562209274811/1562500000000) (49990696795317/50000000000000) (1928972760719/100000000000000) (1928972760861/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/524288) = (5057/262144) by norm_num] at h5
  have h6 := trig_dbl (5057/262144) (1562209274811/1562500000000) (49990696795317/50000000000000) (1928972760719/100000000000000) (1928972760861/100000000000000) (99962790637793/100000000000000) (99962790643253/100000000000000) (49962790637793/50000000000000) (49962790643253/50000000000000) (771445539239/20000000000000) (1928613848293/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/262144) = (5057/131072) by norm_num] at h6
  have h7 := trig_dbl (5057/131072) (49962790637793/50000000000000) (49962790643253/50000000000000) (771445539239/20000000000000) (1928613848293/50000000000000) (99851217932637/100000000000000) (49925608977231/50000000000000) (49851217932637/50000000000000) (24925608977231/25000000000000) (7708714393091/100000000000000) (1927178598679/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/131072) = (5057/65536) by norm_num] at h7
  have h8 := trig_dbl (5057/65536) (49851217932637/50000000000000) (24925608977231/25000000000000) (7708714393091/100000000000000) (1927178598679/25000000000000) (9940575717469/10000000000000) (99405757261731/100000000000000) (4940575717469/5000000000000) (49405757261731/50000000000000) (15371552047617/100000000000000) (3842888014397/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/65536) = (5057/32768) by norm_num] at h8
  have h9 := trig_dbl (5057/32768) (4940575717469/5000000000000) (49405757261731/50000000000000) (15371552047617/100000000000000) (3842888014397/25000000000000) (97637153680177/100000000000000) (24409288506051/25000000000000) (47637153680177/50000000000000) (11909288506051/12500000000000) (15188863357253/50000000000000) (30377726787731/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/32768) = (5057/16384) by norm_num] at h9
  have h10 := trig_dbl (5057/16384) (47637153680177/50000000000000) (11909288506051/12500000000000) (15188863357253/50000000000000) (30377726787731/100000000000000) (709155753359/781250000000) (9077193774103/10000000000000) (318530753359/390625000000) (4077193774103/5000000000000) (57884337438133/100000000000000) (28942168997847/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/16384) = (5057/8192) by norm_num] at h10
  have h11 := trig_dbl (5057/8192) (318530753359/390625000000) (4077193774103/5000000000000) (57884337438133/100000000000000) (28942168997847/50000000000000) (66494032009921/100000000000000) (33247018143169/50000000000000) (16494032009921/50000000000000) (8247018143169/25000000000000) (94402261052697/100000000000000) (94402264997647/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/8192) = (5057/4096) by norm_num] at h11
  exact h11

theorem cs_21 : ((-3764773816891/10000000000000) ≤ Real.cos (8015/4096) ∧ Real.cos (8015/4096) ≤ (-9411929246941/25000000000000)) ∧ ((92642572100107/100000000000000) ≤ Real.sin (8015/4096) ∧ Real.sin (8015/4096) ≤ (11580323942711/12500000000000)) := by
  have h0 := trig_base (8015/8388608) (9999995435457/10000000000000) (4999997717729/5000000000000) (95546231033/100000000000000) (47773115521/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (8015/8388608) (9999995435457/10000000000000) (4999997717729/5000000000000) (95546231033/100000000000000) (47773115521/50000000000000) (2499997717729/2500000000000) (99999908709181/100000000000000) (1249997717729/1250000000000) (49999908709181/50000000000000) (191092374841/100000000000000) (9554618743/5000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8015/8388608) = (8015/4194304) by norm_num] at h1
  have h2 := trig_dbl (8015/4194304) (1249997717729/1250000000000) (49999908709181/50000000000000) (191092374841/100000000000000) (9554618743/5000000000000) (99999634836973/100000000000000) (49999817418529/50000000000000) (49999634836973/50000000000000) (24999817418529/25000000000000) (191092025941/50000000000000) (382184051921/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8015/4194304) = (8015/2097152) by norm_num] at h2
  have h3 := trig_dbl (8015/2097152) (49999634836973/50000000000000) (24999817418529/25000000000000) (191092025941/50000000000000) (382184051921/100000000000000) (3999941574129/4000000000000) (49999269676783/50000000000000) (1999941574129/2000000000000) (24999269676783/25000000000000) (95545315173/12500000000000) (95545315183/12500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8015/2097152) = (8015/1048576) by norm_num] at h3
  have h4 := trig_dbl (8015/1048576) (1999941574129/2000000000000) (24999269676783/25000000000000) (95545315173/12500000000000) (95545315183/12500000000000) (99994157498239/100000000000000) (24998539374901/25000000000000) (49994157498239/50000000000000) (12498539374901/12500000000000) (1528680384221/100000000000000) (1528680384393/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8015/1048576) = (8015/524288) by norm_num] at h4
  have h5 := trig_dbl (8015/524288) (49994157498239/50000000000000) (12498539374901/12500000000000) (1528680384221/100000000000000) (1528680384393/100000000000000) (99976631358349/100000000000000) (99976631363809/100000000000000) (49976631358349/50000000000000) (49976631363809/50000000000000) (191062719733/6250000000000) (764250879039/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8015/524288) = (8015/262144) by norm_num] at h5
  have h6 := trig_dbl (8015/262144) (49976631358349/50000000000000) (49976631363809/50000000000000) (191062719733/6250000000000) (764250879039/25000000000000) (24976636819283/25000000000000) (99906547298963/100000000000000) (12476636819283/12500000000000) (49906547298963/50000000000000) (1527787377667/25000000000000) (11935838891/195312500000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8015/262144) = (8015/131072) by norm_num] at h6
  have h7 := trig_dbl (8015/131072) (12476636819283/12500000000000) (49906547298963/50000000000000) (1527787377667/25000000000000) (11935838891/195312500000) (12453317305623/12500000000000) (49813269266073/50000000000000) (6203317305623/6250000000000) (24813269266073/25000000000000) (1219945487887/10000000000000) (48797819549/400000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8015/131072) = (8015/65536) by norm_num] at h7
  have h8 := trig_dbl (8015/65536) (6203317305623/6250000000000) (24813269266073/25000000000000) (1219945487887/10000000000000) (48797819549/400000000000) (49255866360629/50000000000000) (98511733067303/100000000000000) (24255866360629/25000000000000) (48511733067303/50000000000000) (24216668662163/100000000000000) (6054167180333/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8015/65536) = (8015/32768) by norm_num] at h8
  have h9 := trig_dbl (8015/32768) (24255866360629/25000000000000) (48511733067303/50000000000000) (24216668662163/100000000000000) (6054167180333/25000000000000) (376542113859/400000000000) (94135529807731/100000000000000) (176542113859/200000000000) (44135529807731/50000000000000) (11747925575381/25000000000000) (46991702751543/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8015/32768) = (8015/16384) by norm_num] at h9
  have h10 := trig_dbl (8015/16384) (176542113859/200000000000) (44135529807731/50000000000000) (11747925575381/25000000000000) (46991702751543/100000000000000) (7791779491451/10000000000000) (15583559931273/20000000000000) (2791779491451/5000000000000) (5583559931273/10000000000000) (41480072290719/50000000000000) (82960147900271/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8015/16384) = (8015/8192) by norm_num] at h10
  have h11 := trig_dbl (8015/8192) (2791779491451/5000000000000) (5583559931273/10000000000000) (41480072290719/50000000000000) (82960147900271/100000000000000) (6235226183109/20000000000000) (15588070753059/50000000000000) (-3764773816891/10000000000000) (-9411929246941/25000000000000) (92642572100107/100000000000000) (11580323942711/12500000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8015/8192) = (8015/4096) by norm_num] at h11
  exact h11

theorem cs_22 : ((10229760062469/50000000000000) ≤ Real.cos (2795/2048) ∧ Real.cos (2795/2048) ≤ (2045953115153/10000000000000)) ∧ ((97884660531893/100000000000000) ≤ Real.sin (2795/2048) ∧ Real.sin (2795/2048) ≤ (4894233315703/5000000000000)) := by
  have h0 := trig_base (2795/4194304) (12499997224611/12500000000000) (99999977796891/100000000000000) (2665519517/4000000000000) (66637987929/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2795/4194304) (12499997224611/12500000000000) (99999977796891/100000000000000) (2665519517/4000000000000) (66637987929/100000000000000) (4999997779689/5000000000000) (99999955593787/100000000000000) (2499997779689/2500000000000) (49999955593787/50000000000000) (66637973129/50000000000000) (133275946267/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2795/4194304) = (2795/2097152) by norm_num] at h1
  have h2 := trig_dbl (2795/2097152) (2499997779689/2500000000000) (49999955593787/50000000000000) (66637973129/50000000000000) (133275946267/100000000000000) (49999911187599/50000000000000) (99999822375227/100000000000000) (24999911187599/25000000000000) (49999822375227/50000000000000) (33318956973/12500000000000) (266551655803/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2795/2097152) = (2795/1048576) by norm_num] at h2
  have h3 := trig_dbl (2795/1048576) (24999911187599/25000000000000) (49999822375227/50000000000000) (33318956973/12500000000000) (266551655803/100000000000000) (49999644751027/50000000000000) (99999289502171/100000000000000) (24999644751027/25000000000000) (49999289502171/50000000000000) (13327535443/2500000000000) (533101417759/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2795/1048576) = (2795/524288) by norm_num] at h3
  have h4 := trig_dbl (2795/524288) (24999644751027/25000000000000) (49999289502171/50000000000000) (13327535443/2500000000000) (533101417759/100000000000000) (12499644753551/12500000000000) (99997158028877/100000000000000) (6249644753551/6250000000000) (49997158028877/50000000000000) (1066187684741/100000000000000) (1066187684823/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2795/524288) = (2795/262144) by norm_num] at h4
  have h5 := trig_dbl (2795/262144) (6249644753551/6250000000000) (49997158028877/50000000000000) (1066187684741/100000000000000) (1066187684823/100000000000000) (3124644763647/3125000000000) (4999431621929/5000000000000) (1562144763647/1562500000000) (2499431621929/2500000000000) (2132254166477/100000000000000) (1066127083331/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2795/262144) = (2795/131072) by norm_num] at h5
  have h6 := trig_dbl (2795/131072) (1562144763647/1562500000000) (2499431621929/2500000000000) (2132254166477/100000000000000) (1066127083331/50000000000000) (3998181396627/4000000000000) (99954534923179/100000000000000) (1998181396627/2000000000000) (49954534923179/50000000000000) (852707758317/20000000000000) (1065884698029/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2795/131072) = (2795/65536) by norm_num] at h6
  have h7 := trig_dbl (2795/65536) (1998181396627/2000000000000) (49954534923179/50000000000000) (852707758317/20000000000000) (1065884698029/25000000000000) (19963644469131/20000000000000) (19963644475129/20000000000000) (9963644469131/10000000000000) (9963644475129/10000000000000) (4259661948571/50000000000000) (2129830974871/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2795/65536) = (2795/32768) by norm_num] at h7
  have h8 := trig_dbl (2795/32768) (9963644469131/10000000000000) (9963644475129/10000000000000) (4259661948571/50000000000000) (2129830974871/25000000000000) (24818552776811/25000000000000) (99274211226769/100000000000000) (12318552776811/12500000000000) (49274211226769/50000000000000) (8488351442849/50000000000000) (8488351450293/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2795/32768) = (2795/16384) by norm_num] at h8
  have h9 := trig_dbl (2795/16384) (12318552776811/12500000000000) (49274211226769/50000000000000) (8488351442849/50000000000000) (8488351450293/50000000000000) (97117915209649/100000000000000) (9711791568081/10000000000000) (47117915209649/50000000000000) (4711791568081/5000000000000) (33460545675793/100000000000000) (522821027911/1562500000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2795/16384) = (2795/8192) by norm_num] at h9
  have h10 := trig_dbl (2795/8192) (47117915209649/50000000000000) (4711791568081/5000000000000) (33460545675793/100000000000000) (522821027911/1562500000000) (44401958674073/50000000000000) (88803919124157/100000000000000) (19401958674073/25000000000000) (38803919124157/50000000000000) (7882955770103/12500000000000) (63063646999719/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2795/8192) = (2795/4096) by norm_num] at h10
  have h11 := trig_dbl (2795/4096) (19401958674073/25000000000000) (38803919124157/50000000000000) (7882955770103/12500000000000) (63063646999719/100000000000000) (60229760062469/100000000000000) (12045953115153/20000000000000) (10229760062469/50000000000000) (2045953115153/10000000000000) (97884660531893/100000000000000) (4894233315703/5000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2795/4096) = (2795/2048) by norm_num] at h11
  exact h11

theorem cs_23 : ((-27902983262347/50000000000000) ≤ Real.cos (8859/4096) ∧ Real.cos (8859/4096) ≤ (-27902974680157/50000000000000)) ∧ ((41490037966531/50000000000000) ≤ Real.sin (8859/4096) ∧ Real.sin (8859/4096) ≤ (5186255963573/6250000000000)) := by
  have h0 := trig_base (8859/16777216) (1562499782169/1562500000000) (49999993029409/50000000000000) (1650117261/3125000000000) (26401876177/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (8859/16777216) (1562499782169/1562500000000) (49999993029409/50000000000000) (1650117261/3125000000000) (26401876177/50000000000000) (99999972117633/100000000000000) (49999986058819/50000000000000) (49999972117633/50000000000000) (24999986058819/25000000000000) (105607489981/100000000000000) (52803744993/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/16777216) = (8859/8388608) by norm_num] at h1
  have h2 := trig_dbl (8859/8388608) (49999972117633/50000000000000) (24999986058819/25000000000000) (105607489981/100000000000000) (52803744993/50000000000000) (99999888470563/100000000000000) (12499986058823/12500000000000) (49999888470563/50000000000000) (6249986058823/6250000000000) (105607431089/50000000000000) (211214862189/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/8388608) = (8859/4194304) by norm_num] at h2
  have h3 := trig_dbl (8859/4194304) (49999888470563/50000000000000) (6249986058823/6250000000000) (105607431089/50000000000000) (211214862189/100000000000000) (99999553882749/100000000000000) (49999776941417/50000000000000) (49999553882749/50000000000000) (24999776941417/25000000000000) (422428782089/100000000000000) (13200899441/3125000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/4194304) = (8859/2097152) by norm_num] at h3
  have h4 := trig_dbl (8859/2097152) (49999553882749/50000000000000) (24999776941417/25000000000000) (422428782089/100000000000000) (13200899441/3125000000000) (24999553884739/25000000000000) (99998215539297/100000000000000) (12499553884739/12500000000000) (49998215539297/50000000000000) (844850026067/100000000000000) (168970005223/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/2097152) = (8859/1048576) by norm_num] at h4
  have h5 := trig_dbl (8859/1048576) (12499553884739/12500000000000) (49998215539297/50000000000000) (844850026067/100000000000000) (168970005223/20000000000000) (24998215570799/25000000000000) (99992862284561/100000000000000) (12498215570799/12500000000000) (49992862284561/50000000000000) (337927949611/20000000000000) (422409937041/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/1048576) = (8859/524288) by norm_num] at h5
  have h6 := trig_dbl (8859/524288) (12498215570799/12500000000000) (49992862284561/50000000000000) (337927949611/20000000000000) (422409937041/25000000000000) (12496431396333/12500000000000) (24992862794031/25000000000000) (6246431396333/6250000000000) (12492862794031/12500000000000) (3378797089309/100000000000000) (168939854481/5000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/524288) = (8859/262144) by norm_num] at h6
  have h7 := trig_dbl (8859/262144) (6246431396333/6250000000000) (12492862794031/12500000000000) (3378797089309/100000000000000) (168939854481/5000000000000) (49942918642041/50000000000000) (9988583730591/10000000000000) (24942918642041/25000000000000) (4988583730591/5000000000000) (6753735750559/100000000000000) (84421696899/1250000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/262144) = (8859/131072) by norm_num] at h7
  have h8 := trig_dbl (8859/131072) (24942918642041/25000000000000) (4988583730591/5000000000000) (6753735750559/100000000000000) (84421696899/1250000000000) (24885967615339/25000000000000) (99543870548469/100000000000000) (12385967615339/12500000000000) (49543870548469/50000000000000) (6738315254241/50000000000000) (1684578814637/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/131072) = (8859/65536) by norm_num] at h8
  have h9 := trig_dbl (8859/65536) (12385967615339/12500000000000) (49543870548469/50000000000000) (6738315254241/50000000000000) (1684578814637/12500000000000) (6136487750729/6250000000000) (98183804356939/100000000000000) (3011487750729/3125000000000) (48183804356939/50000000000000) (26707377446711/100000000000000) (26707377510743/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/65536) = (8859/32768) by norm_num] at h9
  have h10 := trig_dbl (8859/32768) (3011487750729/3125000000000) (48183804356939/50000000000000) (26707377446711/100000000000000) (26707377510743/100000000000000) (92867158761377/100000000000000) (92867160092311/100000000000000) (42867158761377/50000000000000) (42867160092311/50000000000000) (25737260811157/50000000000000) (51474522114583/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/32768) = (8859/16384) by norm_num] at h10
  have h11 := trig_dbl (8859/16384) (42867158761377/50000000000000) (42867160092311/50000000000000) (25737260811157/50000000000000) (51474522114583/100000000000000) (18375933002731/25000000000000) (73503736575193/100000000000000) (5875933002731/12500000000000) (23503736575193/50000000000000) (44131329810993/50000000000000) (44131331603221/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/16384) = (8859/8192) by norm_num] at h11
  have h12 := trig_dbl (8859/8192) (5875933002731/12500000000000) (23503736575193/50000000000000) (44131329810993/50000000000000) (44131331603221/50000000000000) (22097016737653/100000000000000) (22097025319843/100000000000000) (-27902983262347/50000000000000) (-27902974680157/50000000000000) (41490037966531/50000000000000) (5186255963573/6250000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/8192) = (8859/4096) by norm_num] at h12
  exact h12

theorem cs_24 : ((3804684782791/50000000000000) ≤ Real.cos (3061/2048) ∧ Real.cos (3061/2048) ≤ (1902345656423/25000000000000)) ∧ ((1557969695967/1562500000000) ≤ Real.sin (3061/2048) ∧ Real.sin (3061/2048) ≤ (9971006828993/10000000000000)) := by
  have h0 := trig_base (3061/4194304) (99999973369649/100000000000000) (99999973369653/100000000000000) (72979920583/100000000000000) (72979920587/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (3061/4194304) (99999973369649/100000000000000) (99999973369653/100000000000000) (72979920583/100000000000000) (72979920587/100000000000000) (19999989347861/20000000000000) (49999973369657/50000000000000) (9999989347861/10000000000000) (24999973369657/25000000000000) (18244975287/12500000000000) (29191960461/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/4194304) = (3061/2097152) by norm_num] at h1
  have h2 := trig_dbl (3061/2097152) (9999989347861/10000000000000) (24999973369657/25000000000000) (18244975287/12500000000000) (29191960461/20000000000000) (99999786957333/100000000000000) (9999978695737/10000000000000) (49999786957333/50000000000000) (4999978695737/5000000000000) (58383858727/20000000000000) (145959646827/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/2097152) = (3061/1048576) by norm_num] at h2
  have h3 := trig_dbl (3061/1048576) (49999786957333/50000000000000) (4999978695737/5000000000000) (58383858727/20000000000000) (145959646827/50000000000000) (99999147831147/100000000000000) (24413854451/24414062500) (49999147831147/50000000000000) (12206823201/12207031250) (583836099619/100000000000000) (291918049829/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/1048576) = (3061/524288) by norm_num] at h3
  have h4 := trig_dbl (3061/524288) (49999147831147/50000000000000) (12206823201/12207031250) (583836099619/100000000000000) (291918049829/50000000000000) (19999318270727/20000000000000) (12499573919279/12500000000000) (9999318270727/10000000000000) (6249573919279/6250000000000) (14595653727/1250000000000) (583826149121/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/524288) = (3061/262144) by norm_num] at h4
  have h5 := trig_dbl (3061/262144) (9999318270727/10000000000000) (6249573919279/6250000000000) (14595653727/1250000000000) (583826149121/50000000000000) (49993182939647/50000000000000) (99986365881683/100000000000000) (24993182939647/25000000000000) (49986365881683/50000000000000) (2335145391769/100000000000000) (1167572695981/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/262144) = (3061/131072) by norm_num] at h5
  have h6 := trig_dbl (3061/131072) (24993182939647/25000000000000) (49986365881683/50000000000000) (2335145391769/100000000000000) (1167572695981/50000000000000) (19989094190549/20000000000000) (999454709623/1000000000000) (9989094190549/10000000000000) (499454709623/500000000000) (1167254319343/25000000000000) (2334508638991/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/131072) = (3061/65536) by norm_num] at h6
  have h7 := trig_dbl (3061/65536) (9989094190549/10000000000000) (499454709623/500000000000) (1167254319343/25000000000000) (2334508638991/50000000000000) (99782002747659/100000000000000) (99782002785839/100000000000000) (49782002747659/50000000000000) (49782002785839/50000000000000) (9327850672193/100000000000000) (4663925337599/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/65536) = (3061/32768) by norm_num] at h7
  have h8 := trig_dbl (3061/32768) (49782002747659/50000000000000) (49782002785839/50000000000000) (9327850672193/100000000000000) (4663925337599/50000000000000) (99129911902717/100000000000000) (24782478013693/25000000000000) (49129911902717/50000000000000) (12282478013693/12500000000000) (9287181755857/50000000000000) (2321795441493/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/32768) = (3061/16384) by norm_num] at h8
  have h9 := trig_dbl (3061/16384) (49129911902717/50000000000000) (12282478013693/12500000000000) (9287181755857/50000000000000) (2321795441493/12500000000000) (96549929742749/100000000000000) (48274965170193/50000000000000) (46549929742749/50000000000000) (23274965170193/25000000000000) (36502273719181/100000000000000) (36502273871911/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/16384) = (3061/8192) by norm_num] at h9
  have h10 := trig_dbl (3061/8192) (46549929742749/50000000000000) (23274965170193/25000000000000) (36502273719181/100000000000000) (36502273871911/100000000000000) (43337919181097/50000000000000) (5417240036737/6250000000000) (18337919181097/25000000000000) (2292240036737/3125000000000) (33983565541569/50000000000000) (33983566120063/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/8192) = (3061/4096) by norm_num] at h10
  have h11 := trig_dbl (3061/4096) (18337919181097/25000000000000) (2292240036737/3125000000000) (33983565541569/50000000000000) (33983566120063/50000000000000) (53804684782791/100000000000000) (26902345656423/50000000000000) (3804684782791/50000000000000) (1902345656423/25000000000000) (1557969695967/1562500000000) (9971006828993/10000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/4096) = (3061/2048) by norm_num] at h11
  exact h11

theorem cs_25 : ((-35801564298233/50000000000000) ≤ Real.cos (9703/4096) ∧ Real.cos (9703/4096) ≤ (-35801555234499/50000000000000)) ∧ ((69806813827617/100000000000000) ≤ Real.sin (9703/4096) ∧ Real.sin (9703/4096) ≤ (69806840078769/100000000000000)) := by
  have h0 := trig_base (9703/16777216) (99999983275917/100000000000000) (1249999790949/1250000000000) (144585959/250000000000) (57834383603/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (9703/16777216) (99999983275917/100000000000000) (1249999790949/1250000000000) (144585959/250000000000) (57834383603/100000000000000) (24999991637959/25000000000000) (99999966551843/100000000000000) (12499991637959/12500000000000) (49999966551843/50000000000000) (23133749571/20000000000000) (57834373931/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/16777216) = (9703/8388608) by norm_num] at h1
  have h2 := trig_dbl (9703/8388608) (12499991637959/12500000000000) (49999966551843/50000000000000) (23133749571/20000000000000) (57834373931/50000000000000) (24999966551847/25000000000000) (99999866207417/100000000000000) (12499966551847/12500000000000) (49999866207417/50000000000000) (231337340953/100000000000000) (28917167621/12500000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/8388608) = (9703/4194304) by norm_num] at h2
  have h3 := trig_dbl (9703/4194304) (12499966551847/12500000000000) (49999866207417/50000000000000) (231337340953/100000000000000) (28917167621/12500000000000) (24999866207567/25000000000000) (19999892966077/20000000000000) (12499866207567/12500000000000) (9999892966077/10000000000000) (28917090241/6250000000000) (28917090243/6250000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/4194304) = (9703/2097152) by norm_num] at h3
  have h4 := trig_dbl (9703/2097152) (12499866207567/12500000000000) (9999892966077/10000000000000) (28917090241/6250000000000) (28917090243/6250000000000) (6249866208283/6250000000000) (99997859332997/100000000000000) (3124866208283/3125000000000) (49997859332997/50000000000000) (925336983359/100000000000000) (462668491713/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/2097152) = (9703/1048576) by norm_num] at h4
  have h5 := trig_dbl (9703/1048576) (3124866208283/3125000000000) (49997859332997/50000000000000) (925336983359/100000000000000) (462668491713/50000000000000) (9999143751341/10000000000000) (99991437515287/100000000000000) (4999143751341/5000000000000) (49991437515287/50000000000000) (925297366583/50000000000000) (1850594733319/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/1048576) = (9703/524288) by norm_num] at h5
  have h6 := trig_dbl (9703/524288) (4999143751341/5000000000000) (49991437515287/50000000000000) (925297366583/50000000000000) (1850594733319/100000000000000) (99965752986287/100000000000000) (49982876496897/50000000000000) (49965752986287/50000000000000) (24982876496897/25000000000000) (925138909657/25000000000000) (1850277819537/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/524288) = (9703/262144) by norm_num] at h6
  have h7 := trig_dbl (9703/262144) (49965752986287/50000000000000) (24982876496897/25000000000000) (925138909657/25000000000000) (1850277819537/50000000000000) (19972611771893/20000000000000) (49931529444737/50000000000000) (9972611771893/10000000000000) (24931529444737/25000000000000) (7396041958067/100000000000000) (7396041960071/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/262144) = (9703/131072) by norm_num] at h7
  have h8 := trig_dbl (9703/131072) (9972611771893/10000000000000) (24931529444737/25000000000000) (7396041958067/100000000000000) (7396041960071/100000000000000) (49726492776449/50000000000000) (99452985672607/100000000000000) (24726492776449/25000000000000) (49452985672607/50000000000000) (7375785509643/50000000000000) (7375785516081/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/131072) = (9703/65536) by norm_num] at h8
  have h9 := trig_dbl (9703/65536) (24726492776449/25000000000000) (49452985672607/50000000000000) (7375785509643/50000000000000) (7375785516081/50000000000000) (19564782240761/20000000000000) (97823911677403/100000000000000) (9564782240761/10000000000000) (47823911677403/50000000000000) (29180369139971/100000000000000) (29180369236079/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/65536) = (9703/32768) by norm_num] at h9
  have h10 := trig_dbl (9703/32768) (9564782240761/10000000000000) (47823911677403/50000000000000) (29180369139971/100000000000000) (29180369236079/100000000000000) (91485059313177/100000000000000) (45742530562561/50000000000000) (41485059313177/50000000000000) (20742530562561/25000000000000) (6977596913221/12500000000000) (5582077604241/10000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/32768) = (9703/16384) by norm_num] at h10
  have h11 := trig_dbl (9703/16384) (41485059313177/50000000000000) (20742530562561/25000000000000) (6977596913221/12500000000000) (5582077604241/10000000000000) (8605050731089/12500000000000) (13768082372441/20000000000000) (2355050731089/6250000000000) (3768082372441/10000000000000) (23157281744673/25000000000000) (18525826449369/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/16384) = (9703/8192) by norm_num] at h11
  have h12 := trig_dbl (9703/8192) (2355050731089/6250000000000) (3768082372441/10000000000000) (23157281744673/25000000000000) (18525826449369/20000000000000) (14198435701767/100000000000000) (14198444765501/100000000000000) (-35801564298233/50000000000000) (-35801555234499/50000000000000) (69806813827617/100000000000000) (69806840078769/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/8192) = (9703/4096) by norm_num] at h12
  exact h12

theorem cs_26 : ((7032045737773/50000000000000) ≤ Real.cos (183/128) ∧ Real.cos (183/128) ≤ (7032051060329/50000000000000)) ∧ ((49503030355227/50000000000000) ≤ Real.sin (183/128) ∧ Real.sin (183/128) ≤ (99006066651087/100000000000000)) := by
  have h0 := trig_base (183/262144) (12499996954193/12500000000000) (99999975633547/100000000000000) (69808954289/100000000000000) (69808954293/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (183/262144) (12499996954193/12500000000000) (99999975633547/100000000000000) (69808954289/100000000000000) (69808954293/100000000000000) (99999951267093/100000000000000) (999999512671/1000000000000) (49999951267093/50000000000000) (499999512671/500000000000) (69808937279/50000000000000) (139617874567/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/262144) = (183/131072) by norm_num] at h1
  have h2 := trig_dbl (183/131072) (49999951267093/50000000000000) (499999512671/500000000000) (69808937279/50000000000000) (139617874567/100000000000000) (49999902534233/50000000000000) (19999961013699/20000000000000) (24999902534233/25000000000000) (9999961013699/10000000000000) (69808869239/25000000000000) (11169419079/4000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/131072) = (183/65536) by norm_num] at h2
  have h3 := trig_dbl (183/65536) (24999902534233/25000000000000) (9999961013699/10000000000000) (69808869239/25000000000000) (11169419079/4000000000000) (99999220275383/100000000000000) (199998440551/200000000000) (49999220275383/50000000000000) (99998440551/100000000000) (1745214927/312500000000) (558468776679/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/65536) = (183/32768) by norm_num] at h3
  have h4 := trig_dbl (183/32768) (49999220275383/50000000000000) (99998440551/100000000000) (1745214927/312500000000) (558468776679/100000000000000) (1999937622517/2000000000000) (99996881126319/100000000000000) (999937622517/1000000000000) (49996881126319/50000000000000) (223384027041/20000000000000) (1116920135287/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/32768) = (183/16384) by norm_num] at h4
  have h5 := trig_dbl (183/16384) (999937622517/1000000000000) (49996881126319/50000000000000) (223384027041/20000000000000) (1116920135287/100000000000000) (19997504978499/20000000000000) (99987524894371/100000000000000) (9997504978499/10000000000000) (49987524894371/50000000000000) (558425232269/25000000000000) (1116850464631/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/16384) = (183/8192) by norm_num] at h5
  have h6 := trig_dbl (183/8192) (9997504978499/10000000000000) (49987524894371/50000000000000) (558425232269/25000000000000) (1116850464631/50000000000000) (12493763224389/12500000000000) (19990021160523/20000000000000) (6243763224389/6250000000000) (9990021160523/10000000000000) (4466287231783/100000000000000) (4466287232323/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/8192) = (183/4096) by norm_num] at h6
  have h7 := trig_dbl (183/4096) (6243763224389/6250000000000) (9990021160523/10000000000000) (4466287231783/100000000000000) (4466287232323/100000000000000) (19960104551543/20000000000000) (49900261393849/50000000000000) (9960104551543/10000000000000) (24900261393849/25000000000000) (2230915197389/25000000000000) (8923660791977/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/4096) = (183/2048) by norm_num] at h7
  have h8 := trig_dbl (183/2048) (9960104551543/10000000000000) (24900261393849/25000000000000) (2230915197389/25000000000000) (8923660791977/100000000000000) (99203682677667/100000000000000) (49601841398561/50000000000000) (49203682677667/50000000000000) (24601841398561/25000000000000) (1111007430581/6250000000000) (8888059452411/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/2048) = (183/1024) by norm_num] at h8
  have h9 := trig_dbl (183/1024) (49203682677667/50000000000000) (24601841398561/25000000000000) (1111007430581/6250000000000) (8888059452411/50000000000000) (96840095561781/100000000000000) (12105012003999/12500000000000) (46840095561781/50000000000000) (5855012003999/6250000000000) (4373252565347/12500000000000) (546656572473/1562500000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/1024) = (183/512) by norm_num] at h9
  have h10 := trig_dbl (183/512) (46840095561781/50000000000000) (5855012003999/6250000000000) (4373252565347/12500000000000) (546656572473/1562500000000) (87759782089471/100000000000000) (1755195677029/2000000000000) (37759782089471/50000000000000) (755195677029/1000000000000) (6554994178453/10000000000000) (65549942658957/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/512) = (183/256) by norm_num] at h10
  have h11 := trig_dbl (183/256) (37759782089471/50000000000000) (755195677029/1000000000000) (6554994178453/10000000000000) (65549942658957/100000000000000) (57032045737773/100000000000000) (57032051060329/100000000000000) (7032045737773/50000000000000) (7032051060329/50000000000000) (49503030355227/50000000000000) (99006066651087/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(183/256) = (183/128) by norm_num] at h11
  exact h11

theorem cs_27 : ((-32022072841713/50000000000000) ≤ Real.cos (9281/4096) ∧ Real.cos (9281/4096) ≤ (-6404413051909/10000000000000)) ∧ ((76800695086683/100000000000000) ≤ Real.sin (9281/4096) ∧ Real.sin (9281/4096) ≤ (4800044651817/6250000000000)) := by
  have h0 := trig_base (9281/16777216) (99999984699001/100000000000000) (99999984699003/100000000000000) (27659533997/50000000000000) (13829766999/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (9281/16777216) (99999984699001/100000000000000) (99999984699003/100000000000000) (27659533997/50000000000000) (13829766999/25000000000000) (24999992349501/25000000000000) (99999969398009/100000000000000) (12499992349501/12500000000000) (49999969398009/50000000000000) (110638119059/100000000000000) (13829764883/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/16777216) = (9281/8388608) by norm_num] at h1
  have h2 := trig_dbl (9281/8388608) (12499992349501/12500000000000) (49999969398009/50000000000000) (110638119059/100000000000000) (13829764883/12500000000000) (99999877592053/100000000000000) (49999938796037/50000000000000) (49999877592053/50000000000000) (24999938796037/25000000000000) (6914878209/3125000000000) (221276102699/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/8388608) = (9281/4194304) by norm_num] at h2
  have h3 := trig_dbl (9281/4194304) (49999877592053/50000000000000) (24999938796037/25000000000000) (6914878209/3125000000000) (221276102699/100000000000000) (99999510368811/100000000000000) (781246174757/781250000000) (49999510368811/50000000000000) (390621174757/390625000000) (442551121937/100000000000000) (442551121961/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/4194304) = (9281/2097152) by norm_num] at h3
  have h4 := trig_dbl (9281/2097152) (49999510368811/50000000000000) (390621174757/390625000000) (442551121937/100000000000000) (442551121961/100000000000000) (99998041484833/100000000000000) (49999020742587/50000000000000) (49998041484833/50000000000000) (24999020742587/25000000000000) (2212733941/250000000000) (885093576451/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/2097152) = (9281/1048576) by norm_num] at h4
  have h5 := trig_dbl (9281/1048576) (49998041484833/50000000000000) (24999020742587/25000000000000) (2212733941/250000000000) (885093576451/100000000000000) (99992166092763/100000000000000) (6249510380883/6250000000000) (49992166092763/50000000000000) (3124510380883/3125000000000) (110632363377/6250000000000) (1770117814147/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/1048576) = (9281/524288) by norm_num] at h5
  have h6 := trig_dbl (9281/524288) (49992166092763/50000000000000) (3124510380883/3125000000000) (110632363377/6250000000000) (1770117814147/100000000000000) (781005209577/781250000000) (24992166707829/25000000000000) (390380209577/390625000000) (12492166707829/12500000000000) (3539680950513/100000000000000) (3539680950841/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/524288) = (9281/262144) by norm_num] at h6
  have h7 := trig_dbl (9281/262144) (390380209577/390625000000) (12492166707829/12500000000000) (3539680950513/100000000000000) (3539680950841/100000000000000) (12484338321767/12500000000000) (99874706595963/100000000000000) (6234338321767/6250000000000) (49874706595963/50000000000000) (88436569043/1250000000000) (707492552487/10000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/262144) = (9281/131072) by norm_num] at h7
  have h8 := trig_dbl (9281/131072) (6234338321767/6250000000000) (49874706595963/50000000000000) (88436569043/1250000000000) (707492552487/10000000000000) (49749727117123/50000000000000) (12437431790167/12500000000000) (24749727117123/25000000000000) (6187431790167/6250000000000) (14114393380617/100000000000000) (882149586853/6250000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/131072) = (9281/65536) by norm_num] at h8
  have h9 := trig_dbl (9281/65536) (24749727117123/25000000000000) (6187431790167/6250000000000) (14114393380617/100000000000000) (882149586853/6250000000000) (12250979847441/12500000000000) (49003919562201/50000000000000) (6000979847441/6250000000000) (24003919562201/25000000000000) (27946190767519/100000000000000) (2794619083457/10000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/65536) = (9281/32768) by norm_num] at h9
  have h10 := trig_dbl (9281/32768) (6000979847441/6250000000000) (24003919562201/25000000000000) (27946190767519/100000000000000) (2794619083457/10000000000000) (46095051685623/50000000000000) (92190104695779/100000000000000) (21095051685623/25000000000000) (42190104695779/50000000000000) (53665448834759/100000000000000) (10733089869807/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/32768) = (9281/16384) by norm_num] at h10
  have h11 := trig_dbl (9281/16384) (21095051685623/25000000000000) (42190104695779/50000000000000) (53665448834759/100000000000000) (10733089869807/20000000000000) (4450012056191/6250000000000) (2225006167801/3125000000000) (1325012056191/3125000000000) (662506167801/1562500000000) (90566033352111/100000000000000) (90566037063273/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/16384) = (9281/8192) by norm_num] at h11
  have h12 := trig_dbl (9281/8192) (1325012056191/3125000000000) (662506167801/1562500000000) (90566033352111/100000000000000) (90566037063273/100000000000000) (17977927158287/100000000000000) (3595586948091/20000000000000) (-32022072841713/50000000000000) (-6404413051909/10000000000000) (76800695086683/100000000000000) (4800044651817/6250000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/8192) = (9281/4096) by norm_num] at h12
  exact h12

theorem cs_28 : ((-1342242202103/25000000000000) ≤ Real.cos (3327/2048) ∧ Real.cos (3327/2048) ≤ (-671119274711/12500000000000)) ∧ ((99855759239511/100000000000000) ≤ Real.sin (3327/2048) ∧ Real.sin (3327/2048) ≤ (12481971128323/12500000000000)) := by
  have h0 := trig_base (3327/4194304) (99999968540209/100000000000000) (49999984270107/50000000000000) (39660926473/50000000000000) (79321852951/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (3327/4194304) (99999968540209/100000000000000) (49999984270107/50000000000000) (39660926473/50000000000000) (79321852951/100000000000000) (99999937080427/100000000000000) (49999968540219/50000000000000) (49999937080427/50000000000000) (24999968540219/25000000000000) (158643655983/100000000000000) (79321827997/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/4194304) = (3327/2097152) by norm_num] at h1
  have h2 := trig_dbl (3327/2097152) (49999937080427/50000000000000) (24999968540219/25000000000000) (158643655983/100000000000000) (79321827997/50000000000000) (49999874160933/50000000000000) (99999748321911/100000000000000) (24999874160933/25000000000000) (49999748321911/50000000000000) (158643456347/50000000000000) (317286912717/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/2097152) = (3327/1048576) by norm_num] at h2
  have h3 := trig_dbl (3327/1048576) (24999874160933/25000000000000) (49999748321911/50000000000000) (158643456347/50000000000000) (317286912717/100000000000000) (99998993289997/100000000000000) (49999496645089/50000000000000) (49998993289997/50000000000000) (24999496645089/25000000000000) (31728531561/5000000000000) (158642657817/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/1048576) = (3327/524288) by norm_num] at h3
  have h4 := trig_dbl (3327/524288) (49998993289997/50000000000000) (24999496645089/25000000000000) (31728531561/5000000000000) (158642657817/25000000000000) (49997986600263/50000000000000) (99995973201251/100000000000000) (24997986600263/25000000000000) (49995973201251/50000000000000) (253823141859/20000000000000) (1269115709397/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/524288) = (3327/262144) by norm_num] at h4
  have h5 := trig_dbl (3327/262144) (24997986600263/25000000000000) (49995973201251/50000000000000) (253823141859/20000000000000) (1269115709397/100000000000000) (24995973362677/25000000000000) (99983893453609/100000000000000) (12495973362677/12500000000000) (49983893453609/50000000000000) (2538026999611/100000000000000) (634506749963/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/262144) = (3327/131072) by norm_num] at h5
  have h6 := trig_dbl (3327/131072) (12495973362677/12500000000000) (49983893453609/50000000000000) (2538026999611/100000000000000) (634506749963/25000000000000) (99935584179669/100000000000000) (9993558419127/10000000000000) (49935584179669/50000000000000) (4993558419127/5000000000000) (5074418844943/100000000000000) (126860471143/2500000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/131072) = (3327/65536) by norm_num] at h6
  have h7 := trig_dbl (3327/65536) (49935584179669/50000000000000) (4993558419127/5000000000000) (5074418844943/100000000000000) (126860471143/2500000000000) (1558476604603/1562500000000) (99742502740937/100000000000000) (777226604603/781250000000) (49742502740937/50000000000000) (10135762775781/100000000000000) (10135762779689/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/65536) = (3327/32768) by norm_num] at h7
  have h8 := trig_dbl (3327/32768) (777226604603/781250000000) (49742502740937/50000000000000) (10135762775781/100000000000000) (10135762779689/100000000000000) (98972662972859/100000000000000) (19794532631457/20000000000000) (48972662972859/50000000000000) (9794532631457/10000000000000) (20167128287441/100000000000000) (20167128314007/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/32768) = (3327/16384) by norm_num] at h8
  have h9 := trig_dbl (3327/16384) (48972662972859/50000000000000) (9794532631457/10000000000000) (20167128287441/100000000000000) (20167128314007/100000000000000) (95932868746129/100000000000000) (23983217367169/25000000000000) (45932868746129/50000000000000) (11483217367169/12500000000000) (790110381401/2000000000000) (7901103854173/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/16384) = (3327/8192) by norm_num] at h9
  have h10 := trig_dbl (3327/8192) (45932868746129/50000000000000) (11483217367169/12500000000000) (790110381401/2000000000000) (7901103854173/20000000000000) (21098284312491/25000000000000) (42196569952529/50000000000000) (8598284312491/12500000000000) (17196569952529/25000000000000) (18146018221923/25000000000000) (72584074398437/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/8192) = (3327/4096) by norm_num] at h10
  have h11 := trig_dbl (3327/4096) (8598284312491/12500000000000) (17196569952529/25000000000000) (18146018221923/25000000000000) (72584074398437/100000000000000) (23657757797897/50000000000000) (11828880725289/25000000000000) (-1342242202103/25000000000000) (-671119274711/12500000000000) (99855759239511/100000000000000) (12481971128323/12500000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/4096) = (3327/2048) by norm_num] at h11
  exact h11

theorem cs_29 : ((-21092716625483/25000000000000) ≤ Real.cos (10547/4096) ∧ Real.cos (10547/4096) ≤ (-42185428587263/50000000000000)) ∧ ((26840065961001/50000000000000) ≤ Real.sin (10547/4096) ∧ Real.sin (10547/4096) ≤ (53680150207059/100000000000000)) := by
  have h0 := trig_base (10547/16777216) (49999990119973/50000000000000) (24999995059987/25000000000000) (62865014703/100000000000000) (12573002941/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (10547/16777216) (49999990119973/50000000000000) (24999995059987/25000000000000) (62865014703/100000000000000) (12573002941/20000000000000) (19999992095979/20000000000000) (999999604799/1000000000000) (9999992095979/10000000000000) (499999604799/500000000000) (125730004561/100000000000000) (62865002283/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10547/16777216) = (10547/8388608) by norm_num] at h1
  have h2 := trig_dbl (10547/8388608) (9999992095979/10000000000000) (499999604799/500000000000) (125730004561/100000000000000) (62865002283/50000000000000) (49999920959821/50000000000000) (99999841919663/100000000000000) (24999920959821/25000000000000) (49999841919663/50000000000000) (251459810367/100000000000000) (125729905189/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10547/8388608) = (10547/4194304) by norm_num] at h2
  have h3 := trig_dbl (10547/4194304) (24999920959821/25000000000000) (49999841919663/50000000000000) (251459810367/100000000000000) (125729905189/50000000000000) (99999367679567/100000000000000) (24999841919913/25000000000000) (49999367679567/50000000000000) (12499841919913/12500000000000) (502918030699/100000000000000) (251459015361/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10547/4194304) = (10547/2097152) by norm_num] at h3
  have h4 := trig_dbl (10547/2097152) (49999367679567/50000000000000) (12499841919913/12500000000000) (502918030699/100000000000000) (251459015361/50000000000000) (99997470734261/100000000000000) (49998735367301/50000000000000) (49997470734261/50000000000000) (24998735367301/25000000000000) (7857994853/781250000000) (62863958827/6250000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10547/2097152) = (10547/1048576) by norm_num] at h4
  have h5 := trig_dbl (10547/1048576) (49997470734261/50000000000000) (24998735367301/25000000000000) (7857994853/781250000000) (62863958827/6250000000000) (99989883192931/100000000000000) (12498735399287/12500000000000) (49989883192931/50000000000000) (6248735399287/6250000000000) (2011544922587/100000000000000) (1005772461349/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10547/1048576) = (10547/524288) by norm_num] at h5
  have h6 := trig_dbl (10547/524288) (49989883192931/50000000000000) (6248735399287/6250000000000) (2011544922587/100000000000000) (1005772461349/50000000000000) (19991907373143/20000000000000) (3998381474847/4000000000000) (9991907373143/10000000000000) (1998381474847/2000000000000) (2011137914349/50000000000000) (4022275829031/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10547/524288) = (10547/262144) by norm_num] at h6
  have h7 := trig_dbl (10547/262144) (9991907373143/10000000000000) (1998381474847/2000000000000) (2011137914349/50000000000000) (4022275829031/100000000000000) (99838212953469/100000000000000) (24959553243823/25000000000000) (49838212953469/50000000000000) (12459553243823/12500000000000) (2009510375479/25000000000000) (8038041503461/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10547/262144) = (10547/131072) by norm_num] at h7
  have h8 := trig_dbl (10547/131072) (49838212953469/50000000000000) (12459553243823/12500000000000) (2009510375479/25000000000000) (8038041503461/100000000000000) (99353898815813/100000000000000) (99353898902823/100000000000000) (49353898815813/50000000000000) (49353898902823/50000000000000) (4006016241013/25000000000000) (320481299483/2000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10547/131072) = (10547/65536) by norm_num] at h8
  have h9 := trig_dbl (10547/65536) (49353898815813/50000000000000) (49353898902823/50000000000000) (4006016241013/25000000000000) (320481299483/2000000000000) (4871614656643/5000000000000) (97432293476403/100000000000000) (2371614656643/2500000000000) (47432293476403/50000000000000) (31634003234153/100000000000000) (31634003309859/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10547/65536) = (10547/32768) by norm_num] at h9
  have h10 := trig_dbl (10547/32768) (2371614656643/2500000000000) (47432293476403/50000000000000) (31634003234153/100000000000000) (31634003309859/100000000000000) (44996448636831/50000000000000) (17998579715453/20000000000000) (19996448636831/25000000000000) (7998579715453/10000000000000) (60018932574727/100000000000000) (6001893315307/10000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10547/32768) = (10547/16384) by norm_num] at h10
  have h11 := trig_dbl (10547/16384) (19996448636831/25000000000000) (7998579715453/10000000000000) (60018932574727/100000000000000) (6001893315307/10000000000000) (63977273293667/100000000000000) (63977277464457/100000000000000) (13977273293667/50000000000000) (13977277464457/50000000000000) (24003310049359/25000000000000) (3000413882883/3125000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10547/16384) = (10547/8192) by norm_num] at h11
  have h12 := trig_dbl (10547/8192) (13977273293667/50000000000000) (13977277464457/50000000000000) (24003310049359/25000000000000) (3000413882883/3125000000000) (3907283374517/50000000000000) (7814571412737/100000000000000) (-21092716625483/25000000000000) (-42185428587263/50000000000000) (26840065961001/50000000000000) (53680150207059/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10547/8192) = (10547/4096) by norm_num] at h12
  exact h12

theorem cs_30 : ((-1142554015157/6250000000000) ≤ Real.cos (7187/4096) ∧ Real.cos (7187/4096) ≤ (-1142553035877/6250000000000)) ∧ ((98314843805097/100000000000000) ≤ Real.sin (7187/4096) ∧ Real.sin (7187/4096) ≤ (98314855657691/100000000000000)) := by
  have h0 := trig_base (7187/8388608) (19999992659671/20000000000000) (99999963298361/100000000000000) (17135141183/20000000000000) (42837852961/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (7187/8388608) (19999992659671/20000000000000) (99999963298361/100000000000000) (17135141183/20000000000000) (42837852961/50000000000000) (99999926596723/100000000000000) (781249426537/781250000000) (49999926596723/50000000000000) (390624426537/390625000000) (171351348941/100000000000000) (42837837239/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7187/8388608) = (7187/4194304) by norm_num] at h1
  have h2 := trig_dbl (7187/4194304) (49999926596723/50000000000000) (390624426537/390625000000) (171351348941/100000000000000) (42837837239/25000000000000) (99999706387107/100000000000000) (2499992659679/2500000000000) (49999706387107/50000000000000) (1249992659679/1250000000000) (342702194771/100000000000000) (342702194803/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7187/4194304) = (7187/2097152) by norm_num] at h2
  have h3 := trig_dbl (7187/2097152) (49999706387107/50000000000000) (1249992659679/1250000000000) (342702194771/100000000000000) (342702194803/100000000000000) (24999706387969/25000000000000) (99998825552089/100000000000000) (12499706387969/12500000000000) (49998825552089/50000000000000) (68540036467/10000000000000) (10709380699/1562500000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7187/2097152) = (7187/1048576) by norm_num] at h3
  have h4 := trig_dbl (7187/1048576) (12499706387969/12500000000000) (49998825552089/50000000000000) (68540036467/10000000000000) (10709380699/1562500000000) (99995302262677/100000000000000) (9999530226353/10000000000000) (49995302262677/50000000000000) (4999530226353/5000000000000) (1370768530653/100000000000000) (1370768530791/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7187/1048576) = (7187/524288) by norm_num] at h4
  have h5 := trig_dbl (7187/524288) (49995302262677/50000000000000) (4999530226353/5000000000000) (1370768530653/100000000000000) (1370768530791/100000000000000) (99981209933457/100000000000000) (9998120993687/10000000000000) (49981209933457/50000000000000) (4998120993687/5000000000000) (1370639740443/50000000000000) (274127948121/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7187/524288) = (7187/262144) by norm_num] at h5
  have h6 := trig_dbl (7187/262144) (49981209933457/50000000000000) (4998120993687/5000000000000) (1370639740443/50000000000000) (274127948121/10000000000000) (24981213464123/25000000000000) (99924853870139/100000000000000) (12481213464123/12500000000000) (49924853870139/50000000000000) (5480498608817/100000000000000) (68506232623/1250000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7187/262144) = (7187/131072) by norm_num] at h6
  have h7 := trig_dbl (7187/131072) (12481213464123/12500000000000) (49924853870139/50000000000000) (5480498608817/100000000000000) (68506232623/1250000000000) (99699641303683/100000000000000) (9969964135819/10000000000000) (49699641303683/50000000000000) (4969964135819/5000000000000) (2188904736847/20000000000000) (10944523689271/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7187/131072) = (7187/65536) by norm_num] at h7
  have h8 := trig_dbl (7187/65536) (49699641303683/50000000000000) (4969964135819/5000000000000) (2188904736847/20000000000000) (10944523689271/100000000000000) (9880217382859/10000000000000) (98802174045309/100000000000000) (4880217382859/5000000000000) (48802174045309/50000000000000) (4351511210769/20000000000000) (543938902193/2500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7187/65536) = (7187/32768) by norm_num] at h8
  have h9 := trig_dbl (7187/32768) (4880217382859/5000000000000) (48802174045309/50000000000000) (4351511210769/20000000000000) (543938902193/2500000000000) (23816521703959/25000000000000) (47633043830973/50000000000000) (11316521703959/12500000000000) (22633043830973/25000000000000) (42472641305001/100000000000000) (2123632077987/5000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7187/32768) = (7187/16384) by norm_num] at h9
  have h10 := trig_dbl (7187/16384) (11316521703959/12500000000000) (22633043830973/25000000000000) (42472641305001/100000000000000) (2123632077987/5000000000000) (5122546539047/6250000000000) (2049018692219/2500000000000) (1997546539047/3125000000000) (799018692219/1250000000000) (76902810744401/100000000000000) (15380562528621/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7187/16384) = (7187/8192) by norm_num] at h10
  have h11 := trig_dbl (7187/8192) (1997546539047/3125000000000) (799018692219/1250000000000) (76902810744401/100000000000000) (15380562528621/20000000000000) (5107445984843/12500000000000) (5107446964123/12500000000000) (-1142554015157/6250000000000) (-1142553035877/6250000000000) (98314843805097/100000000000000) (98314855657691/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7187/8192) = (7187/4096) by norm_num] at h11
  exact h11

theorem cs_31 : ((-46780192243647/50000000000000) ≤ Real.cos (5695/2048) ∧ Real.cos (5695/2048) ≤ (-46780188338283/50000000000000)) ∧ ((35305159667019/100000000000000) ≤ Real.sin (5695/2048) ∧ Real.sin (5695/2048) ≤ (882629579431/2500000000000)) := by
  have h0 := trig_base (5695/8388608) (24999994238737/25000000000000) (99999976954951/100000000000000) (33944842591/50000000000000) (33944842593/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (5695/8388608) (24999994238737/25000000000000) (99999976954951/100000000000000) (33944842591/50000000000000) (33944842593/50000000000000) (99999953909901/100000000000000) (24999988477477/25000000000000) (49999953909901/50000000000000) (12499988477477/12500000000000) (135779339073/100000000000000) (67889669541/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5695/8388608) = (5695/4194304) by norm_num] at h1
  have h2 := trig_dbl (5695/4194304) (49999953909901/50000000000000) (12499988477477/12500000000000) (135779339073/100000000000000) (67889669541/50000000000000) (12499976954961/12500000000000) (99999815639717/100000000000000) (6249976954961/6250000000000) (49999815639717/50000000000000) (135779213911/50000000000000) (271558427841/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5695/4194304) = (5695/2097152) by norm_num] at h2
  have h3 := trig_dbl (5695/2097152) (6249976954961/6250000000000) (49999815639717/50000000000000) (135779213911/50000000000000) (271558427841/100000000000000) (99999262560111/100000000000000) (24999815640057/25000000000000) (49999262560111/50000000000000) (12499815640057/12500000000000) (27155742653/5000000000000) (543114853099/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5695/2097152) = (5695/1048576) by norm_num] at h3
  have h4 := trig_dbl (5695/1048576) (49999262560111/50000000000000) (12499815640057/12500000000000) (27155742653/5000000000000) (543114853099/100000000000000) (24999262565549/25000000000000) (19999410052533/20000000000000) (12499262565549/12500000000000) (9999410052533/10000000000000) (1086213685537/100000000000000) (1086213685619/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5695/1048576) = (5695/524288) by norm_num] at h4
  have h5 := trig_dbl (5695/524288) (12499262565549/12500000000000) (9999410052533/10000000000000) (1086213685537/100000000000000) (1086213685619/100000000000000) (49994100698411/50000000000000) (99988201398699/100000000000000) (24994100698411/25000000000000) (49988201398699/50000000000000) (2172299209251/100000000000000) (543074802359/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5695/524288) = (5695/262144) by norm_num] at h5
  have h6 := trig_dbl (5695/262144) (24994100698411/25000000000000) (49988201398699/50000000000000) (2172299209251/100000000000000) (543074802359/25000000000000) (99952811155569/100000000000000) (24988202790769/25000000000000) (49952811155569/50000000000000) (12488202790769/12500000000000) (4343573214647/100000000000000) (4343573215181/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5695/262144) = (5695/131072) by norm_num] at h6
  have h7 := trig_dbl (5695/131072) (49952811155569/50000000000000) (12488202790769/12500000000000) (4343573214647/100000000000000) (4343573215181/100000000000000) (99811333693757/100000000000000) (49905666861879/50000000000000) (49811333693757/50000000000000) (24905666861879/25000000000000) (1735789540253/20000000000000) (4339473851819/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5695/131072) = (5695/65536) by norm_num] at h7
  have h8 := trig_dbl (5695/65536) (49811333693757/50000000000000) (24905666861879/25000000000000) (1735789540253/20000000000000) (4339473851819/50000000000000) (6202922410877/6250000000000) (6202922418349/6250000000000) (3077922410877/3125000000000) (3077922418349/3125000000000) (3458479680467/20000000000000) (17292398417479/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5695/65536) = (5695/32768) by norm_num] at h8
  have h9 := trig_dbl (5695/32768) (3077922410877/3125000000000) (3077922418349/3125000000000) (3458479680467/20000000000000) (17292398417479/100000000000000) (97009729201959/100000000000000) (24252432418241/25000000000000) (47009729201959/50000000000000) (11752432418241/12500000000000) (3406378277143/10000000000000) (34063782883957/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5695/32768) = (5695/16384) by norm_num] at h9
  have h10 := trig_dbl (5695/16384) (47009729201959/50000000000000) (11752432418241/12500000000000) (3406378277143/10000000000000) (34063782883957/100000000000000) (4419829279283/5000000000000) (88396587357007/100000000000000) (1919829279283/2500000000000) (38396587357007/50000000000000) (64053168147171/100000000000000) (12810633800107/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5695/16384) = (5695/8192) by norm_num] at h10
  have h11 := trig_dbl (5695/8192) (1919829279283/2500000000000) (38396587357007/50000000000000) (64053168147171/100000000000000) (12810633800107/20000000000000) (14742977846369/25000000000000) (58971916826571/100000000000000) (2242977846369/12500000000000) (8971916826571/50000000000000) (4918845905591/5000000000000) (98376923960887/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5695/8192) = (5695/4096) by norm_num] at h11
  have h12 := trig_dbl (5695/4096) (2242977846369/12500000000000) (8971916826571/50000000000000) (4918845905591/5000000000000) (98376923960887/100000000000000) (3219807756353/100000000000000) (3219811661717/100000000000000) (-46780192243647/50000000000000) (-46780188338283/50000000000000) (35305159667019/100000000000000) (882629579431/2500000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5695/4096) = (5695/2048) by norm_num] at h12
  exact h12

theorem cs_32 : ((-3857553274223/12500000000000) ≤ Real.cos (7719/4096) ∧ Real.cos (7719/4096) ≤ (-3086040784797/10000000000000)) ∧ ((95119043846149/100000000000000) ≤ Real.sin (7719/4096) ∧ Real.sin (7719/4096) ≤ (95119059543523/100000000000000)) := by
  have h0 := trig_base (7719/8388608) (24999989415939/25000000000000) (24999989415941/25000000000000) (46008818807/50000000000000) (92017637623/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (7719/8388608) (24999989415939/25000000000000) (24999989415941/25000000000000) (46008818807/50000000000000) (92017637623/100000000000000) (99999915327529/100000000000000) (49999957663773/50000000000000) (49999915327529/50000000000000) (24999957663773/25000000000000) (92017598657/50000000000000) (184035197333/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/8388608) = (7719/4194304) by norm_num] at h1
  have h2 := trig_dbl (7719/4194304) (49999915327529/50000000000000) (24999957663773/25000000000000) (92017598657/50000000000000) (184035197333/100000000000000) (49999830655201/50000000000000) (99999661310471/100000000000000) (24999830655201/25000000000000) (49999661310471/50000000000000) (368069771319/100000000000000) (184034885679/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/4194304) = (7719/2097152) by norm_num] at h2
  have h3 := trig_dbl (7719/2097152) (24999830655201/25000000000000) (49999661310471/50000000000000) (368069771319/100000000000000) (184034885679/50000000000000) (24999661311549/25000000000000) (99998645246473/100000000000000) (12499661311549/12500000000000) (49998645246473/50000000000000) (736134556181/100000000000000) (736134556261/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/2097152) = (7719/1048576) by norm_num] at h3
  have h4 := trig_dbl (7719/1048576) (12499661311549/12500000000000) (49998645246473/50000000000000) (736134556181/100000000000000) (736134556261/100000000000000) (49997290529099/50000000000000) (99994581059307/100000000000000) (24997290529099/25000000000000) (49994581059307/50000000000000) (736114610559/50000000000000) (1472229221287/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/1048576) = (7719/524288) by norm_num] at h4
  have h5 := trig_dbl (7719/524288) (24997290529099/25000000000000) (49994581059307/50000000000000) (736114610559/50000000000000) (1472229221287/100000000000000) (99978325407389/100000000000000) (3999133016473/4000000000000) (49978325407389/50000000000000) (1999133016473/2000000000000) (2944139325257/100000000000000) (2944139325661/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/524288) = (7719/262144) by norm_num] at h5
  have h6 := trig_dbl (7719/262144) (49978325407389/50000000000000) (1999133016473/2000000000000) (2944139325257/100000000000000) (2944139325661/100000000000000) (49956660210537/50000000000000) (99913320438811/100000000000000) (24956660210537/25000000000000) (49913320438811/50000000000000) (1177145225939/20000000000000) (2942863065513/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/262144) = (7719/131072) by norm_num] at h6
  have h7 := trig_dbl (7719/131072) (24956660210537/25000000000000) (49913320438811/50000000000000) (1177145225939/20000000000000) (2942863065513/50000000000000) (3114174444321/3125000000000) (49826791144549/50000000000000) (1551674444321/1562500000000) (24826791144549/25000000000000) (5875522684443/50000000000000) (293776134393/2500000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/131072) = (7719/65536) by norm_num] at h7
  have h8 := trig_dbl (7719/65536) (1551674444321/1562500000000) (24826791144549/25000000000000) (5875522684443/50000000000000) (293776134393/2500000000000) (98619129084267/100000000000000) (9861912936561/10000000000000) (48619129084267/50000000000000) (4861912936561/5000000000000) (4667851978997/20000000000000) (466785198837/2000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/65536) = (7719/32768) by norm_num] at h8
  have h9 := trig_dbl (7719/32768) (48619129084267/50000000000000) (4861912936561/5000000000000) (4667851978997/20000000000000) (466785198837/2000000000000) (11819098564563/12500000000000) (94552789610797/100000000000000) (5569098564563/6250000000000) (44552789610797/50000000000000) (45389379582621/100000000000000) (45389379936417/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/32768) = (7719/16384) by norm_num] at h9
  have h10 := trig_dbl (7719/16384) (5569098564563/6250000000000) (44552789610797/50000000000000) (45389379582621/100000000000000) (45389379936417/100000000000000) (79398038583853/100000000000000) (39699021242079/50000000000000) (29398038583853/50000000000000) (14699021242079/25000000000000) (80888937177593/100000000000000) (80888939794869/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/16384) = (7719/8192) by norm_num] at h10
  have h11 := trig_dbl (7719/8192) (29398038583853/50000000000000) (14699021242079/25000000000000) (80888937177593/100000000000000) (80888939794869/100000000000000) (8642446725777/25000000000000) (6913959215203/20000000000000) (-3857553274223/12500000000000) (-3086040784797/10000000000000) (95119043846149/100000000000000) (95119059543523/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/8192) = (7719/4096) by norm_num] at h11
  exact h11

theorem cs_33 : ((-49402303810419/50000000000000) ≤ Real.cos (6117/2048) ∧ Real.cos (6117/2048) ≤ (-49402301789837/50000000000000)) ∧ ((15415884171537/100000000000000) ≤ Real.sin (6117/2048) ∧ Real.sin (6117/2048) ≤ (1926988928313/12500000000000)) := by
  have h0 := trig_base (6117/8388608) (99999973413131/100000000000000) (19999994682627/20000000000000) (36460157977/50000000000000) (36460157979/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (6117/8388608) (99999973413131/100000000000000) (19999994682627/20000000000000) (36460157977/50000000000000) (36460157979/50000000000000) (99999946826269/100000000000000) (49999973413139/50000000000000) (49999946826269/50000000000000) (24999973413139/25000000000000) (145840593133/100000000000000) (72920296571/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/8388608) = (6117/4194304) by norm_num] at h1
  have h2 := trig_dbl (6117/4194304) (49999946826269/50000000000000) (24999973413139/25000000000000) (145840593133/100000000000000) (72920296571/50000000000000) (99999787305189/100000000000000) (49999893652613/50000000000000) (49999787305189/50000000000000) (24999893652613/25000000000000) (29168087607/10000000000000) (291680876089/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/4194304) = (6117/2097152) by norm_num] at h2
  have h3 := trig_dbl (6117/2097152) (49999787305189/50000000000000) (24999893652613/25000000000000) (29168087607/10000000000000) (291680876089/100000000000000) (19999829844513/20000000000000) (49999574611357/50000000000000) (9999829844513/10000000000000) (24999574611357/25000000000000) (583359270579/100000000000000) (583359270619/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/2097152) = (6117/1048576) by norm_num] at h3
  have h4 := trig_dbl (6117/1048576) (9999829844513/10000000000000) (24999574611357/25000000000000) (583359270579/100000000000000) (583359270619/100000000000000) (24999149229803/25000000000000) (99996596919809/100000000000000) (12499149229803/12500000000000) (49996596919809/50000000000000) (1166698688801/100000000000000) (583349344443/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/1048576) = (6117/524288) by norm_num] at h4
  have h5 := trig_dbl (6117/524288) (12499149229803/12500000000000) (49996596919809/50000000000000) (1166698688801/100000000000000) (583349344443/50000000000000) (49993194070043/50000000000000) (3999455525699/4000000000000) (24993194070043/25000000000000) (1999455525699/2000000000000) (1166619281403/50000000000000) (466647712601/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/524288) = (6117/262144) by norm_num] at h5
  have h6 := trig_dbl (6117/262144) (24993194070043/25000000000000) (1999455525699/2000000000000) (1166619281403/50000000000000) (466647712601/20000000000000) (99945559971653/100000000000000) (99945559981207/100000000000000) (49945559971653/50000000000000) (49945559981207/50000000000000) (4665206736953/100000000000000) (186608269503/4000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/262144) = (6117/131072) by norm_num] at h6
  have h7 := trig_dbl (6117/131072) (49945559971653/50000000000000) (49945559981207/50000000000000) (4665206736953/100000000000000) (186608269503/4000000000000) (99782358435279/100000000000000) (49891179236727/50000000000000) (49782358435279/50000000000000) (24891179236727/25000000000000) (372810180577/4000000000000) (2330063629363/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/131072) = (6117/65536) by norm_num] at h7
  have h8 := trig_dbl (6117/65536) (49782358435279/50000000000000) (24891179236727/25000000000000) (372810180577/4000000000000) (2330063629363/25000000000000) (99131328455143/100000000000000) (4956566430359/5000000000000) (49131328455143/50000000000000) (2456566430359/2500000000000) (3711874007561/20000000000000) (3711874011613/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/65536) = (6117/32768) by norm_num] at h8
  have h9 := trig_dbl (6117/32768) (49131328455143/50000000000000) (2456566430359/2500000000000) (3711874007561/20000000000000) (3711874011613/20000000000000) (19311099486137/20000000000000) (96555498028269/100000000000000) (9311099486137/10000000000000) (46555498028269/50000000000000) (36473860209917/100000000000000) (18236930181301/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/32768) = (6117/16384) by norm_num] at h9
  have h10 := trig_dbl (6117/16384) (9311099486137/10000000000000) (46555498028269/50000000000000) (36473860209917/100000000000000) (18236930181301/50000000000000) (4334828682037/5000000000000) (86696575866407/100000000000000) (1834828682037/2500000000000) (36696575866407/50000000000000) (33961174105799/50000000000000) (3396117468389/5000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/16384) = (6117/8192) by norm_num] at h10
  have h11 := trig_dbl (6117/8192) (1834828682037/2500000000000) (36696575866407/50000000000000) (33961174105799/50000000000000) (3396117468389/5000000000000) (5386554067881/10000000000000) (53865547212759/100000000000000) (386554067881/5000000000000) (3865547212759/50000000000000) (19940139623991/20000000000000) (49850352931987/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/8192) = (6117/4096) by norm_num] at h11
  have h12 := trig_dbl (6117/4096) (386554067881/5000000000000) (3865547212759/50000000000000) (19940139623991/20000000000000) (49850352931987/50000000000000) (597696189581/100000000000000) (597698210163/100000000000000) (-49402303810419/50000000000000) (-49402301789837/50000000000000) (15415884171537/100000000000000) (1926988928313/12500000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/4096) = (6117/2048) by norm_num] at h12
  exact h12

theorem cs_34 : ((-21460056282281/50000000000000) ≤ Real.cos (8251/4096) ∧ Real.cos (8251/4096) ≤ (-21460046252097/50000000000000)) ∧ ((45160444067893/50000000000000) ≤ Real.sin (8251/4096) ∧ Real.sin (8251/4096) ≤ (18064181526077/20000000000000)) := by
  have h0 := trig_base (8251/16777216) (99999987906739/100000000000000) (99999987906741/100000000000000) (49179790421/100000000000000) (24589895211/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (8251/16777216) (99999987906739/100000000000000) (99999987906741/100000000000000) (49179790421/100000000000000) (24589895211/50000000000000) (99999975813479/100000000000000) (24999993953371/25000000000000) (49999975813479/50000000000000) (12499993953371/12500000000000) (98359568947/100000000000000) (1967191379/2000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/16777216) = (8251/8388608) by norm_num] at h1
  have h2 := trig_dbl (8251/8388608) (49999975813479/50000000000000) (12499993953371/12500000000000) (98359568947/100000000000000) (1967191379/2000000000000) (99999903253939/100000000000000) (2499997581349/2500000000000) (49999903253939/50000000000000) (1249997581349/1250000000000) (98359521367/50000000000000) (196719042741/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/8388608) = (8251/4194304) by norm_num] at h2
  have h3 := trig_dbl (8251/4194304) (49999903253939/50000000000000) (1249997581349/1250000000000) (98359521367/50000000000000) (196719042741/100000000000000) (9999961301613/10000000000000) (19999922603243/20000000000000) (4999961301613/5000000000000) (9999922603243/10000000000000) (98359331049/25000000000000) (393437324211/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/4194304) = (8251/2097152) by norm_num] at h3
  have h4 := trig_dbl (8251/2097152) (4999961301613/5000000000000) (9999922603243/10000000000000) (98359331049/25000000000000) (393437324211/100000000000000) (9999845207051/10000000000000) (99998452070851/100000000000000) (4999845207051/5000000000000) (49998452070851/50000000000000) (196717139559/25000000000000) (196717139567/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/2097152) = (8251/1048576) by norm_num] at h4
  have h5 := trig_dbl (8251/1048576) (4999845207051/5000000000000) (49998452070851/50000000000000) (196717139559/25000000000000) (196717139567/25000000000000) (99993808377883/100000000000000) (6249613023703/6250000000000) (49993808377883/50000000000000) (3124613023703/3125000000000) (157368839579/10000000000000) (314737679173/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/1048576) = (8251/524288) by norm_num] at h5
  have h6 := trig_dbl (8251/524288) (49993808377883/50000000000000) (3124613023703/3125000000000) (157368839579/10000000000000) (314737679173/20000000000000) (99975235044979/100000000000000) (99975235050439/100000000000000) (49975235044979/50000000000000) (49975235050439/50000000000000) (24585836283/781250000000) (3146987044461/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/524288) = (8251/262144) by norm_num] at h6
  have h7 := trig_dbl (8251/262144) (49975235044979/50000000000000) (49975235050439/50000000000000) (24585836283/781250000000) (3146987044461/100000000000000) (19980192942407/20000000000000) (49950482366933/50000000000000) (9980192942407/10000000000000) (24950482366933/25000000000000) (6290856688743/100000000000000) (1258171337981/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/262144) = (8251/131072) by norm_num] at h7
  have h8 := trig_dbl (8251/131072) (9980192942407/10000000000000) (24950482366933/25000000000000) (6290856688743/100000000000000) (1258171337981/20000000000000) (9960425116767/10000000000000) (49802125627411/50000000000000) (4960425116767/5000000000000) (24802125627411/25000000000000) (12556792705337/100000000000000) (12556792713151/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/131072) = (8251/65536) by norm_num] at h8
  have h9 := trig_dbl (8251/65536) (4960425116767/5000000000000) (24802125627411/25000000000000) (12556792705337/100000000000000) (12556792713151/100000000000000) (98423269356211/100000000000000) (98423269702061/100000000000000) (48423269356211/50000000000000) (48423269702061/50000000000000) (6228702992159/25000000000000) (4982962405583/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/65536) = (8251/32768) by norm_num] at h9
  have h10 := trig_dbl (8251/32768) (48423269356211/50000000000000) (48423269702061/50000000000000) (6228702992159/25000000000000) (4982962405583/20000000000000) (46896260302883/50000000000000) (46896260972771/50000000000000) (21896260302883/25000000000000) (21896260972771/25000000000000) (6032283254583/12500000000000) (12064566624039/25000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/32768) = (8251/16384) by norm_num] at h10
  have h11 := trig_dbl (8251/16384) (21896260302883/25000000000000) (21896260972771/25000000000000) (6032283254583/12500000000000) (12064566624039/25000000000000) (76711394440257/100000000000000) (4794462445877/6250000000000) (26711394440257/50000000000000) (1669462445877/3125000000000) (16906808878473/20000000000000) (8453404778347/10000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/16384) = (8251/8192) by norm_num] at h11
  have h12 := trig_dbl (8251/8192) (26711394440257/50000000000000) (1669462445877/3125000000000) (16906808878473/20000000000000) (8453404778347/10000000000000) (28539943717719/100000000000000) (28539953747903/100000000000000) (-21460056282281/50000000000000) (-21460046252097/50000000000000) (45160444067893/50000000000000) (18064181526077/20000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/8192) = (8251/4096) by norm_num] at h12
  exact h12

theorem cs_35 : ((-3120892352011/3125000000000) ≤ Real.cos (6539/2048) ∧ Real.cos (6539/2048) ≤ (-312089230431/312500000000)) ∧ ((-2562809772297/50000000000000) ≤ Real.sin (6539/2048) ∧ Real.sin (6539/2048) ≤ (-5125589285683/100000000000000)) := by
  have h0 := trig_base (6539/8388608) (99999969618241/100000000000000) (49999984809123/50000000000000) (77950946541/100000000000000) (15590189309/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (6539/8388608) (99999969618241/100000000000000) (49999984809123/50000000000000) (77950946541/100000000000000) (15590189309/20000000000000) (99999939236491/100000000000000) (49999969618251/50000000000000) (49999939236491/50000000000000) (24999969618251/25000000000000) (38975461429/25000000000000) (6236073829/4000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/8388608) = (6539/4194304) by norm_num] at h1
  have h2 := trig_dbl (6539/4194304) (49999939236491/50000000000000) (24999969618251/25000000000000) (38975461429/25000000000000) (6236073829/4000000000000) (99999756946111/100000000000000) (24999939236539/25000000000000) (49999756946111/50000000000000) (12499939236539/12500000000000) (155901656253/50000000000000) (12472132501/4000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/4194304) = (6539/2097152) by norm_num] at h2
  have h3 := trig_dbl (6539/2097152) (49999756946111/50000000000000) (12499939236539/12500000000000) (155901656253/50000000000000) (12472132501/4000000000000) (99999027786807/100000000000000) (24999756946747/25000000000000) (49999027786807/50000000000000) (12499756946747/12500000000000) (623603593611/100000000000000) (623603593651/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/2097152) = (6539/1048576) by norm_num] at h3
  have h4 := trig_dbl (6539/1048576) (49999027786807/50000000000000) (12499756946747/12500000000000) (623603593611/100000000000000) (623603593651/100000000000000) (19999222237007/20000000000000) (624975694911/625000000000) (9999222237007/10000000000000) (312475694911/312500000000) (311795734049/25000000000000) (1247182936281/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/1048576) = (6539/524288) by norm_num] at h4
  have h5 := trig_dbl (6539/524288) (9999222237007/10000000000000) (312475694911/312500000000) (311795734049/25000000000000) (1247182936281/100000000000000) (19996889069011/20000000000000) (24996111336989/25000000000000) (9996889069011/10000000000000) (12496111336989/12500000000000) (498834373969/20000000000000) (623542967513/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/524288) = (6539/262144) by norm_num] at h5
  have h6 := trig_dbl (6539/262144) (9996889069011/10000000000000) (12496111336989/12500000000000) (498834373969/20000000000000) (623542967513/25000000000000) (99937791058111/100000000000000) (99937791069713/100000000000000) (49937791058111/50000000000000) (49937791069713/50000000000000) (4986791900377/100000000000000) (4986791901081/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/262144) = (6539/131072) by norm_num] at h6
  have h7 := trig_dbl (6539/131072) (49937791058111/50000000000000) (49937791069713/50000000000000) (4986791900377/100000000000000) (4986791901081/100000000000000) (49875659515271/50000000000000) (99751319076893/100000000000000) (24875659515271/25000000000000) (49751319076893/50000000000000) (2490293719713/25000000000000) (9961174882573/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/131072) = (6539/65536) by norm_num] at h7
  have h8 := trig_dbl (6539/65536) (24875659515271/25000000000000) (49751319076893/50000000000000) (2490293719713/25000000000000) (9961174882573/100000000000000) (1980154996223/2000000000000) (99007749995633/100000000000000) (980154996223/1000000000000) (49007749995633/50000000000000) (19823263572671/100000000000000) (3964652719709/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/65536) = (6539/32768) by norm_num] at h8
  have h9 := trig_dbl (6539/32768) (980154996223/1000000000000) (49007749995633/50000000000000) (19823263572671/100000000000000) (3964652719709/20000000000000) (9607038166209/10000000000000) (96070382385379/100000000000000) (4607038166209/5000000000000) (46070382385379/50000000000000) (38859741664397/100000000000000) (19429870930701/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/32768) = (6539/16384) by norm_num] at h9
  have h10 := trig_dbl (6539/16384) (4607038166209/5000000000000) (46070382385379/50000000000000) (38859741664397/100000000000000) (19429870930701/50000000000000) (679193621277/800000000000) (42449602662701/50000000000000) (279193621277/400000000000) (17449602662701/25000000000000) (71611325190759/100000000000000) (71611326678077/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/16384) = (6539/8192) by norm_num] at h10
  have h11 := trig_dbl (6539/8192) (279193621277/400000000000) (17449602662701/25000000000000) (71611325190759/100000000000000) (71611326678077/100000000000000) (48718173851103/100000000000000) (48718181293783/100000000000000) (-1281826148897/50000000000000) (-1281818706217/50000000000000) (12495890752783/12500000000000) (49983567867253/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/8192) = (6539/4096) by norm_num] at h11
  have h12 := trig_dbl (6539/4096) (-1281826148897/50000000000000) (-1281818706217/50000000000000) (12495890752783/12500000000000) (49983567867253/50000000000000) (4107647989/6250000000000) (410769569/625000000000) (-3120892352011/3125000000000) (-312089230431/312500000000) (-2562809772297/50000000000000) (-5125589285683/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/4096) = (6539/2048) by norm_num] at h12
  exact h12

theorem cs_36 : ((-5918934784831/50000000000000) ≤ Real.cos (865/512) ∧ Real.cos (865/512) ≤ (-1183785313349/10000000000000)) ∧ ((49648421971617/50000000000000) ≤ Real.sin (865/512) ∧ Real.sin (865/512) ≤ (99296855639623/100000000000000)) := by
  have h0 := trig_base (865/1048576) (99999965974663/100000000000000) (99999965974669/100000000000000) (8249281901/10000000000000) (10311602377/12500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (865/1048576) (99999965974663/100000000000000) (99999965974669/100000000000000) (8249281901/10000000000000) (10311602377/12500000000000) (99999931949337/100000000000000) (1999998638987/2000000000000) (49999931949337/50000000000000) (999998638987/1000000000000) (164985581883/100000000000000) (20623197737/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/1048576) = (865/524288) by norm_num] at h1
  have h2 := trig_dbl (865/524288) (49999931949337/50000000000000) (999998638987/1000000000000) (164985581883/100000000000000) (20623197737/12500000000000) (99999727797533/100000000000000) (49999863898793/50000000000000) (49999727797533/50000000000000) (24999863898793/25000000000000) (32997071467/10000000000000) (329970714697/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/524288) = (865/262144) by norm_num] at h2
  have h3 := trig_dbl (865/262144) (49999727797533/50000000000000) (24999863898793/25000000000000) (32997071467/10000000000000) (329970714697/100000000000000) (19999782238619/20000000000000) (24999727798327/25000000000000) (9999782238619/10000000000000) (12499727798327/12500000000000) (329968918293/50000000000000) (659937836641/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/262144) = (865/131072) by norm_num] at h3
  have h4 := trig_dbl (865/131072) (9999782238619/10000000000000) (12499727798327/12500000000000) (329968918293/50000000000000) (659937836641/100000000000000) (499978224099/500000000000) (99995644820653/100000000000000) (249978224099/250000000000) (49995644820653/50000000000000) (1319846931377/100000000000000) (1319846931493/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/131072) = (865/65536) by norm_num] at h4
  have h5 := trig_dbl (865/65536) (249978224099/250000000000) (49995644820653/50000000000000) (1319846931377/100000000000000) (1319846931493/100000000000000) (99982580037903/100000000000000) (24995645010329/25000000000000) (49982580037903/50000000000000) (12495645010329/12500000000000) (527892787181/20000000000000) (2639463936183/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/65536) = (865/32768) by norm_num] at h5
  have h6 := trig_dbl (865/32768) (49982580037903/50000000000000) (12495645010329/12500000000000) (527892787181/20000000000000) (2639463936183/100000000000000) (19986066457963/20000000000000) (99930332303463/100000000000000) (9986066457963/10000000000000) (49930332303463/50000000000000) (5277088697341/100000000000000) (2638544349129/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/32768) = (865/16384) by norm_num] at h6
  have h7 := trig_dbl (865/16384) (9986066457963/10000000000000) (49930332303463/50000000000000) (5277088697341/100000000000000) (2638544349129/50000000000000) (99721523302853/100000000000000) (9972152335737/10000000000000) (49721523302853/50000000000000) (4972152335737/5000000000000) (5269735843621/50000000000000) (2107894338391/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/16384) = (865/8192) by norm_num] at h7
  have h8 := trig_dbl (865/8192) (49721523302853/50000000000000) (4972152335737/5000000000000) (5269735843621/50000000000000) (2107894338391/20000000000000) (49444597591123/50000000000000) (988891953991/1000000000000) (24444597591123/25000000000000) (488891953991/500000000000) (10480771741939/50000000000000) (5240385879059/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/8192) = (865/4096) by norm_num] at h8
  have h9 := trig_dbl (865/4096) (24444597591123/25000000000000) (488891953991/500000000000) (10480771741939/50000000000000) (5240385879059/25000000000000) (95606136222709/100000000000000) (11950767133857/12500000000000) (45606136222709/50000000000000) (5700767133857/6250000000000) (40991719628177/100000000000000) (32024781151/78125000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/4096) = (865/2048) by norm_num] at h9
  have h10 := trig_dbl (865/2048) (45606136222709/50000000000000) (5700767133857/6250000000000) (40991719628177/100000000000000) (32024781151/78125000000) (83196786446571/100000000000000) (83196789541029/100000000000000) (33196786446571/50000000000000) (33196789541029/50000000000000) (74778957974629/100000000000000) (37389479906219/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/2048) = (865/1024) by norm_num] at h10
  have h11 := trig_dbl (865/1024) (33196786446571/50000000000000) (33196789541029/50000000000000) (74778957974629/100000000000000) (37389479906219/50000000000000) (44081065215169/100000000000000) (8816214686651/20000000000000) (-5918934784831/50000000000000) (-1183785313349/10000000000000) (49648421971617/50000000000000) (99296855639623/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(865/1024) = (865/512) by norm_num] at h11
  exact h11

theorem cs_37 : ((-22361055483811/25000000000000) ≤ Real.cos (10969/4096) ∧ Real.cos (10969/4096) ≤ (-44722105831263/50000000000000)) ∧ ((44718351505841/100000000000000) ≤ Real.sin (10969/4096) ∧ Real.sin (10969/4096) ≤ (44718375891681/100000000000000)) := by
  have h0 := trig_base (10969/16777216) (49999989313529/50000000000000) (99999978627061/100000000000000) (13076066039/20000000000000) (32690165099/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (10969/16777216) (49999989313529/50000000000000) (99999978627061/100000000000000) (13076066039/20000000000000) (32690165099/50000000000000) (2499998931353/2500000000000) (99999957254127/100000000000000) (1249998931353/1250000000000) (49999957254127/50000000000000) (65380316221/50000000000000) (130760632449/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10969/16777216) = (10969/8388608) by norm_num] at h1
  have h2 := trig_dbl (10969/8388608) (1249998931353/1250000000000) (49999957254127/50000000000000) (65380316221/50000000000000) (130760632449/100000000000000) (99999829016553/100000000000000) (49999914508291/50000000000000) (49999829016553/50000000000000) (24999914508291/25000000000000) (32690130163/12500000000000) (261521041319/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10969/8388608) = (10969/4194304) by norm_num] at h2
  have h3 := trig_dbl (10969/4194304) (49999829016553/50000000000000) (24999914508291/25000000000000) (32690130163/12500000000000) (261521041319/100000000000000) (99999316067381/100000000000000) (49999658033749/50000000000000) (49999316067381/50000000000000) (24999658033749/25000000000000) (523040293977/100000000000000) (65380036751/12500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10969/4194304) = (10969/2097152) by norm_num] at h3
  have h4 := trig_dbl (10969/2097152) (49999316067381/50000000000000) (24999658033749/25000000000000) (523040293977/100000000000000) (65380036751/12500000000000) (49998632144117/50000000000000) (99997264288703/100000000000000) (24998632144117/25000000000000) (49997264288703/50000000000000) (1046066278981/100000000000000) (523033139523/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10969/2097152) = (10969/1048576) by norm_num] at h4
  have h5 := trig_dbl (10969/1048576) (24998632144117/25000000000000) (49997264288703/50000000000000) (1046066278981/100000000000000) (523033139523/50000000000000) (999890574523/1000000000000) (99989057454177/100000000000000) (499890574523/500000000000) (49989057454177/50000000000000) (130751130533/6250000000000) (2092018088679/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10969/1048576) = (10969/524288) by norm_num] at h5
  have h6 := trig_dbl (10969/524288) (499890574523/500000000000) (49989057454177/50000000000000) (130751130533/6250000000000) (2092018088679/100000000000000) (49978117299387/50000000000000) (99956234606281/100000000000000) (24978117299387/25000000000000) (49956234606281/50000000000000) (4183120496747/100000000000000) (4183120497207/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10969/524288) = (10969/262144) by norm_num] at h6
  have h7 := trig_dbl (10969/262144) (24978117299387/25000000000000) (49956234606281/50000000000000) (4183120496747/100000000000000) (4183120497207/100000000000000) (99825015011509/100000000000000) (12478126880189/12500000000000) (49825015011509/50000000000000) (6228126880189/6250000000000) (8358917955617/100000000000000) (8358917957793/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10969/262144) = (10969/131072) by norm_num] at h7
  have h8 := trig_dbl (10969/131072) (49825015011509/50000000000000) (6228126880189/6250000000000) (8358917955617/100000000000000) (8358917957793/100000000000000) (99301284835883/100000000000000) (24825321238869/25000000000000) (49301284835883/50000000000000) (12325321238869/12500000000000) (16659328504743/100000000000000) (16659328519113/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10969/131072) = (10969/65536) by norm_num] at h8
  have h9 := trig_dbl (10969/65536) (49301284835883/50000000000000) (12325321238869/12500000000000) (16659328504743/100000000000000) (16659328519113/100000000000000) (48612333729377/50000000000000) (48612333965221/50000000000000) (23612333729377/25000000000000) (23612333965221/25000000000000) (1314122079659/4000000000000) (8213263024877/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10969/65536) = (10969/32768) by norm_num] at h9
  have h10 := trig_dbl (10969/32768) (23612333729377/25000000000000) (23612333965221/25000000000000) (1314122079659/4000000000000) (8213263024877/25000000000000) (17841353732719/20000000000000) (89206770445621/100000000000000) (7841353732719/10000000000000) (39206770445621/50000000000000) (31029489106051/50000000000000) (484835773719/781250000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10969/32768) = (10969/16384) by norm_num] at h10
  have h11 := trig_dbl (10969/16384) (7841353732719/10000000000000) (39206770445621/50000000000000) (31029489106051/50000000000000) (484835773719/781250000000) (30743414180813/50000000000000) (2459473358041/4000000000000) (5743414180813/25000000000000) (459473358041/2000000000000) (48662640045219/50000000000000) (97325285806213/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10969/16384) = (10969/8192) by norm_num] at h11
  have h12 := trig_dbl (10969/8192) (5743414180813/25000000000000) (459473358041/2000000000000) (48662640045219/50000000000000) (97325285806213/100000000000000) (2638944516189/50000000000000) (5277894168737/100000000000000) (-22361055483811/25000000000000) (-44722105831263/50000000000000) (44718351505841/100000000000000) (44718375891681/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10969/8192) = (10969/4096) by norm_num] at h12
  exact h12

theorem cs_38 : ((-18484099287707/50000000000000) ≤ Real.cos (7985/4096) ∧ Real.cos (7985/4096) ≤ (-1848408963363/5000000000000)) ∧ ((46457913106489/50000000000000) ≤ Real.sin (7985/4096) ∧ Real.sin (7985/4096) ≤ (18583168761859/20000000000000)) := by
  have h0 := trig_base (7985/8388608) (99999954695631/100000000000000) (2499998867391/2500000000000) (95188603327/100000000000000) (11898575417/12500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (7985/8388608) (99999954695631/100000000000000) (2499998867391/2500000000000) (95188603327/100000000000000) (11898575417/12500000000000) (49999954695641/50000000000000) (99999909391301/100000000000000) (24999954695641/25000000000000) (49999909391301/50000000000000) (47594280101/25000000000000) (190377120423/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/8388608) = (7985/4194304) by norm_num] at h1
  have h2 := trig_dbl (7985/4194304) (24999954695641/25000000000000) (49999909391301/50000000000000) (47594280101/25000000000000) (190377120423/100000000000000) (6249977347841/6250000000000) (99999637565533/100000000000000) (3124977347841/3125000000000) (49999637565533/50000000000000) (190376775407/50000000000000) (190376775427/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/4194304) = (7985/2097152) by norm_num] at h2
  have h3 := trig_dbl (7985/2097152) (3124977347841/3125000000000) (49999637565533/50000000000000) (190376775407/50000000000000) (190376775427/50000000000000) (49999275133539/50000000000000) (99998550267387/100000000000000) (24999275133539/25000000000000) (49998550267387/50000000000000) (380750790849/50000000000000) (38075079089/5000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/2097152) = (7985/1048576) by norm_num] at h3
  have h4 := trig_dbl (7985/1048576) (24999275133539/25000000000000) (49998550267387/50000000000000) (380750790849/50000000000000) (38075079089/5000000000000) (99994201152381/100000000000000) (99994201153617/100000000000000) (49994201152381/50000000000000) (49994201153617/50000000000000) (1522959004439/100000000000000) (1522959004613/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/1048576) = (7985/524288) by norm_num] at h4
  have h5 := trig_dbl (7985/524288) (49994201152381/50000000000000) (49994201153617/50000000000000) (1522959004439/100000000000000) (1522959004613/100000000000000) (99976805954589/100000000000000) (99976805959533/100000000000000) (49976805954589/50000000000000) (49976805959533/50000000000000) (304556475259/10000000000000) (1522782376507/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/524288) = (7985/262144) by norm_num] at h5
  have h6 := trig_dbl (7985/262144) (49976805954589/50000000000000) (49976805959533/50000000000000) (304556475259/10000000000000) (1522782376507/50000000000000) (19981449067381/20000000000000) (99907245356673/100000000000000) (9981449067381/10000000000000) (49907245356673/50000000000000) (6088303946493/100000000000000) (6088303947943/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/262144) = (7985/131072) by norm_num] at h6
  have h7 := trig_dbl (7985/131072) (9981449067381/10000000000000) (49907245356673/50000000000000) (6088303946493/100000000000000) (6088303947943/100000000000000) (99629325484721/100000000000000) (99629325563647/100000000000000) (49629325484721/50000000000000) (49629325563647/50000000000000) (1215401914973/10000000000000) (37981309867/312500000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/131072) = (7985/65536) by norm_num] at h7
  have h8 := trig_dbl (7985/65536) (49629325484721/50000000000000) (49629325563647/50000000000000) (1215401914973/10000000000000) (37981309867/312500000000) (19704559584547/20000000000000) (98522798236099/100000000000000) (9704559584547/10000000000000) (48522798236099/50000000000000) (24127830893179/100000000000000) (3015978868357/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/65536) = (7985/32768) by norm_num] at h8
  have h9 := trig_dbl (7985/32768) (9704559584547/10000000000000) (48522798236099/50000000000000) (24127830893179/100000000000000) (3015978868357/12500000000000) (94178476730023/100000000000000) (94178477946447/100000000000000) (44178476730023/50000000000000) (44178477946447/50000000000000) (9365998901949/20000000000000) (1170749872909/2500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/32768) = (7985/16384) by norm_num] at h9
  have h10 := trig_dbl (7985/16384) (44178476730023/50000000000000) (44178477946447/50000000000000) (9365998901949/20000000000000) (1170749872909/2500000000000) (78069512247407/100000000000000) (78069516546589/100000000000000) (28069512247407/50000000000000) (28069516546589/50000000000000) (41377556454317/50000000000000) (41377557952893/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/16384) = (7985/8192) by norm_num] at h10
  have h11 := trig_dbl (7985/8192) (28069512247407/50000000000000) (28069516546589/50000000000000) (41377556454317/50000000000000) (41377557952893/50000000000000) (31515900712293/100000000000000) (3151591036637/10000000000000) (-18484099287707/50000000000000) (-1848408963363/5000000000000) (46457913106489/50000000000000) (18583168761859/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/8192) = (7985/4096) by norm_num] at h11
  exact h11

theorem cs_39 : ((-49933066740797/50000000000000) ≤ Real.cos (791/256) ∧ Real.cos (791/256) ≤ (-2496653304281/2500000000000)) ∧ ((646570035651/12500000000000) ≤ Real.sin (791/256) ∧ Real.sin (791/256) ≤ (517258600841/10000000000000)) := by
  have h0 := trig_base (791/1048576) (2499999288683/2500000000000) (24999992886831/25000000000000) (75435631271/100000000000000) (3017425251/4000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (791/1048576) (2499999288683/2500000000000) (24999992886831/25000000000000) (75435631271/100000000000000) (3017425251/4000000000000) (12499992886831/12500000000000) (99999943094657/100000000000000) (6249992886831/6250000000000) (49999943094657/50000000000000) (30174243923/20000000000000) (18858902453/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/1048576) = (791/524288) by norm_num] at h1
  have h2 := trig_dbl (791/524288) (6249992886831/6250000000000) (49999943094657/50000000000000) (30174243923/20000000000000) (18858902453/12500000000000) (99999772378721/100000000000000) (49999886189379/50000000000000) (49999772378721/50000000000000) (24999886189379/25000000000000) (150871047907/50000000000000) (301742095833/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/524288) = (791/262144) by norm_num] at h2
  have h3 := trig_dbl (791/262144) (49999772378721/50000000000000) (24999886189379/25000000000000) (150871047907/50000000000000) (301742095833/100000000000000) (24999772379239/25000000000000) (19999817903421/20000000000000) (12499772379239/12500000000000) (9999817903421/10000000000000) (603481444311/100000000000000) (12069628887/2000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/262144) = (791/131072) by norm_num] at h3
  have h4 := trig_dbl (791/131072) (12499772379239/12500000000000) (9999817903421/10000000000000) (603481444311/100000000000000) (12069628887/2000000000000) (99996358100983/100000000000000) (4999817905079/5000000000000) (49996358100983/50000000000000) (2499817905079/2500000000000) (1206940910237/100000000000000) (1206940910319/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/131072) = (791/65536) by norm_num] at h4
  have h5 := trig_dbl (791/65536) (49996358100983/50000000000000) (2499817905079/2500000000000) (1206940910237/100000000000000) (1206940910319/100000000000000) (99985432934469/100000000000000) (99985432936857/100000000000000) (49985432934469/50000000000000) (49985432936857/50000000000000) (2413705998197/100000000000000) (2413705998391/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/65536) = (791/32768) by norm_num] at h5
  have h6 := trig_dbl (791/32768) (49985432934469/50000000000000) (49985432936857/50000000000000) (2413705998197/100000000000000) (2413705998391/100000000000000) (99941740225851/100000000000000) (49970870117701/50000000000000) (49941740225851/50000000000000) (24970870117701/25000000000000) (301625348241/6250000000000) (193040222899/4000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/32768) = (791/16384) by norm_num] at h6
  have h7 := trig_dbl (791/16384) (49941740225851/50000000000000) (24970870117701/25000000000000) (301625348241/6250000000000) (193040222899/4000000000000) (19953419334291/20000000000000) (19953419341923/20000000000000) (9953419334291/10000000000000) (9953419341923/10000000000000) (385630586557/4000000000000) (4820382333503/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/16384) = (791/8192) by norm_num] at h7
  have h8 := trig_dbl (791/8192) (9953419334291/10000000000000) (9953419341923/10000000000000) (385630586557/4000000000000) (4820382333503/50000000000000) (99070556444237/100000000000000) (99070556596167/100000000000000) (49070556444237/50000000000000) (49070556596167/50000000000000) (4797928670163/25000000000000) (9595857350751/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/8192) = (791/4096) by norm_num] at h8
  have h9 := trig_dbl (791/4096) (49070556444237/50000000000000) (49070556596167/50000000000000) (4797928670163/25000000000000) (9595857350751/50000000000000) (96316780389881/100000000000000) (48158390493153/50000000000000) (46316780389881/50000000000000) (23158390493153/25000000000000) (7533984947989/20000000000000) (18834962448751/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/4096) = (791/2048) by norm_num] at h9
  have h10 := trig_dbl (791/2048) (46316780389881/50000000000000) (23158390493153/25000000000000) (7533984947989/20000000000000) (18834962448751/50000000000000) (42904882913689/50000000000000) (42904884018669/50000000000000) (17904882913689/25000000000000) (17904884018669/25000000000000) (13957997051867/20000000000000) (8723748306241/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/2048) = (791/1024) by norm_num] at h10
  have h11 := trig_dbl (791/1024) (17904882913689/25000000000000) (17904884018669/25000000000000) (13957997051867/20000000000000) (8723748306241/12500000000000) (10258714628893/20000000000000) (51293579475519/100000000000000) (258714628893/10000000000000) (1293579475519/50000000000000) (99966521169317/100000000000000) (24991632261009/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/1024) = (791/512) by norm_num] at h11
  have h12 := trig_dbl (791/512) (258714628893/10000000000000) (1293579475519/50000000000000) (99966521169317/100000000000000) (24991632261009/25000000000000) (66933259203/100000000000000) (3346695719/5000000000000) (-49933066740797/50000000000000) (-2496653304281/2500000000000) (646570035651/12500000000000) (517258600841/10000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/512) = (791/256) by norm_num] at h12
  exact h12

theorem cs_40 : ((4880604224779/12500000000000) ≤ Real.cos (4791/4096) ∧ Real.cos (4791/4096) ≤ (19522421300853/50000000000000)) ∧ ((11507809936091/12500000000000) ≤ Real.sin (4791/4096) ∧ Real.sin (4791/4096) ≤ (5753905205393/6250000000000)) := by
  have h0 := trig_base (4791/8388608) (24999995922607/25000000000000) (9999998369043/10000000000000) (28556583759/50000000000000) (356957297/625000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (4791/8388608) (24999995922607/25000000000000) (9999998369043/10000000000000) (28556583759/50000000000000) (356957297/625000000000) (49999983690429/50000000000000) (99999967380863/100000000000000) (24999983690429/25000000000000) (49999967380863/50000000000000) (57113158203/50000000000000) (114226316411/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/8388608) = (4791/4194304) by norm_num] at h1
  have h2 := trig_dbl (4791/4194304) (24999983690429/25000000000000) (49999967380863/50000000000000) (57113158203/50000000000000) (114226316411/100000000000000) (49999934761737/50000000000000) (19999973904699/20000000000000) (24999934761737/25000000000000) (9999973904699/10000000000000) (228452483773/100000000000000) (28556560473/12500000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/4194304) = (4791/2097152) by norm_num] at h2
  have h3 := trig_dbl (4791/2097152) (24999934761737/25000000000000) (9999973904699/10000000000000) (228452483773/100000000000000) (28556560473/12500000000000) (6249967380911/6250000000000) (99999478094661/100000000000000) (3124967380911/3125000000000) (49999478094661/50000000000000) (228451887619/50000000000000) (456903775261/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/2097152) = (4791/1048576) by norm_num] at h3
  have h4 := trig_dbl (4791/1048576) (3124967380911/3125000000000) (49999478094661/50000000000000) (228451887619/50000000000000) (456903775261/100000000000000) (99997912389199/100000000000000) (4999895619477/5000000000000) (49997912389199/50000000000000) (2499895619477/2500000000000) (913798012053/100000000000000) (456899006051/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/1048576) = (4791/524288) by norm_num] at h4
  have h5 := trig_dbl (4791/524288) (49997912389199/50000000000000) (2499895619477/2500000000000) (913798012053/100000000000000) (456899006051/50000000000000) (1249895621639/1250000000000) (19998329946497/20000000000000) (624895621639/625000000000) (9998329946497/10000000000000) (913759858961/50000000000000) (1827519718033/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/524288) = (4791/262144) by norm_num] at h5
  have h6 := trig_dbl (4791/262144) (624895621639/625000000000) (9998329946497/10000000000000) (913759858961/50000000000000) (1827519718033/100000000000000) (99966601713559/100000000000000) (99966601719019/100000000000000) (49966601713559/50000000000000) (49966601719019/50000000000000) (1827214512301/50000000000000) (146177160997/4000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/262144) = (4791/131072) by norm_num] at h6
  have h7 := trig_dbl (4791/131072) (49966601713559/50000000000000) (49966601719019/50000000000000) (1827214512301/50000000000000) (146177160997/4000000000000) (99866451472057/100000000000000) (99866451493883/100000000000000) (49866451472057/50000000000000) (49866451493883/50000000000000) (730397598251/10000000000000) (1460795196791/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/131072) = (4791/65536) by norm_num] at h7
  have h8 := trig_dbl (4791/65536) (49866451472057/50000000000000) (49866451493883/50000000000000) (730397598251/10000000000000) (1460795196791/20000000000000) (497332596483/500000000000) (12433314922959/12500000000000) (247332596483/250000000000) (6183314922959/6250000000000) (3642233638849/25000000000000) (910558410291/6250000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/65536) = (4791/32768) by norm_num] at h8
  have h9 := trig_dbl (4791/32768) (247332596483/250000000000) (6183314922959/6250000000000) (3642233638849/25000000000000) (910558410291/6250000000000) (24469365313209/25000000000000) (3058670674919/3125000000000) (11969365313209/12500000000000) (1496170674919/1562500000000) (5765395858523/20000000000000) (28826979361681/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/32768) = (4791/16384) by norm_num] at h9
  have h10 := trig_dbl (4791/16384) (11969365313209/12500000000000) (1496170674919/1562500000000) (5765395858523/20000000000000) (28826979361681/100000000000000) (2865314120021/3125000000000) (22922513290113/25000000000000) (1302814120021/1562500000000) (10422513290113/12500000000000) (55206503364739/100000000000000) (55206503894327/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/16384) = (4791/8192) by norm_num] at h10
  have h11 := trig_dbl (4791/8192) (1302814120021/1562500000000) (10422513290113/12500000000000) (55206503364739/100000000000000) (55206503894327/100000000000000) (17380604224779/25000000000000) (69522421300853/100000000000000) (4880604224779/12500000000000) (19522421300853/50000000000000) (11507809936091/12500000000000) (5753905205393/6250000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/8192) = (4791/4096) by norm_num] at h11
  exact h11

theorem cs_41 : ((-6985925769691/25000000000000) ≤ Real.cos (3797/2048) ∧ Real.cos (3797/2048) ≤ (-6985921605859/25000000000000)) ∧ ((1920327881351/2000000000000) ≤ Real.sin (3797/2048) ∧ Real.sin (3797/2048) ≤ (24004101976921/25000000000000)) := by
  have h0 := trig_base (3797/4194304) (6249997438989/6250000000000) (99999959023831/100000000000000) (22631880529/25000000000000) (22631880531/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (3797/4194304) (6249997438989/6250000000000) (99999959023831/100000000000000) (22631880529/25000000000000) (22631880531/25000000000000) (6249994877979/6250000000000) (99999918047679/100000000000000) (3124994877979/3125000000000) (49999918047679/50000000000000) (90527485021/50000000000000) (181054970059/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/4194304) = (3797/2097152) by norm_num] at h1
  have h2 := trig_dbl (3797/2097152) (3124994877979/3125000000000) (49999918047679/50000000000000) (90527485021/50000000000000) (181054970059/100000000000000) (24999918047731/25000000000000) (19999934438197/20000000000000) (12499918047731/12500000000000) (9999934438197/10000000000000) (45263668321/12500000000000) (362109346603/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/2097152) = (3797/1048576) by norm_num] at h2
  have h3 := trig_dbl (3797/1048576) (12499918047731/12500000000000) (9999934438197/10000000000000) (45263668321/12500000000000) (362109346603/100000000000000) (49999344383997/50000000000000) (99998688768239/100000000000000) (24999344383997/25000000000000) (49998688768239/50000000000000) (362106972513/50000000000000) (362106972549/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/1048576) = (3797/524288) by norm_num] at h3
  have h4 := trig_dbl (3797/524288) (24999344383997/25000000000000) (49998688768239/50000000000000) (362106972513/50000000000000) (362106972549/50000000000000) (99994755140749/100000000000000) (9999475514173/10000000000000) (49994755140749/50000000000000) (4999475514173/5000000000000) (1448389905551/100000000000000) (1448389905703/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/524288) = (3797/262144) by norm_num] at h4
  have h5 := trig_dbl (3797/262144) (49994755140749/50000000000000) (4999475514173/5000000000000) (1448389905551/100000000000000) (1448389905703/100000000000000) (99979021663337/100000000000000) (49989510833631/50000000000000) (49979021663337/50000000000000) (24989510833631/25000000000000) (1448237973527/50000000000000) (579295189483/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/262144) = (3797/131072) by norm_num] at h5
  have h6 := trig_dbl (3797/131072) (49979021663337/50000000000000) (24989510833631/25000000000000) (1448237973527/50000000000000) (579295189483/20000000000000) (24979026064243/25000000000000) (49958052136333/50000000000000) (12479026064243/12500000000000) (24958052136333/25000000000000) (1158104272841/20000000000000) (5790521365383/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/131072) = (3797/65536) by norm_num] at h6
  have h7 := trig_dbl (3797/65536) (12479026064243/12500000000000) (24958052136333/25000000000000) (1158104272841/20000000000000) (5790521365383/100000000000000) (19932939713543/20000000000000) (99664698630387/100000000000000) (9932939713543/10000000000000) (49664698630387/50000000000000) (2312322144943/20000000000000) (11561610730703/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/65536) = (3797/32768) by norm_num] at h7
  have h8 := trig_dbl (3797/32768) (9932939713543/10000000000000) (49664698630387/50000000000000) (2312322144943/20000000000000) (11561610730703/100000000000000) (98663291352879/100000000000000) (98663291601887/100000000000000) (48663291352879/50000000000000) (48663291601887/50000000000000) (22968156464009/100000000000000) (22968156504889/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/32768) = (3797/16384) by norm_num] at h8
  have h9 := trig_dbl (3797/16384) (48663291352879/50000000000000) (48663291601887/50000000000000) (22968156464009/100000000000000) (22968156504889/100000000000000) (94724637011807/100000000000000) (23681159495303/25000000000000) (44724637011807/50000000000000) (11181159495303/12500000000000) (44708243593863/100000000000000) (174641577743/390625000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/16384) = (3797/8192) by norm_num] at h9
  have h10 := trig_dbl (3797/8192) (44724637011807/50000000000000) (11181159495303/12500000000000) (44708243593863/100000000000000) (174641577743/390625000000) (16002345246703/20000000000000) (80011729702019/100000000000000) (6002345246703/10000000000000) (30011729702019/50000000000000) (39991199323419/50000000000000) (999780011651/1250000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/8192) = (3797/4096) by norm_num] at h10
  have h11 := trig_dbl (3797/4096) (6002345246703/10000000000000) (30011729702019/50000000000000) (39991199323419/50000000000000) (999780011651/1250000000000) (18014074230309/50000000000000) (18014078394141/50000000000000) (-6985925769691/25000000000000) (-6985921605859/25000000000000) (1920327881351/2000000000000) (24004101976921/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3797/4096) = (3797/2048) by norm_num] at h11
  exact h11

theorem cs_42 : ((-27138642761881/50000000000000) ≤ Real.cos (549/256) ∧ Real.cos (549/256) ≤ (-84808231253/156250000000)) ∧ ((8398794652973/10000000000000) ≤ Real.sin (549/256) ∧ Real.sin (549/256) ≤ (83987966028487/100000000000000)) := by
  have h0 := trig_base (549/1048576) (24999996573467/25000000000000) (9999998629387/10000000000000) (26178358789/50000000000000) (2617835879/5000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (549/1048576) (24999996573467/25000000000000) (9999998629387/10000000000000) (26178358789/50000000000000) (2617835879/5000000000000) (99999972587737/100000000000000) (49999986293871/50000000000000) (49999972587737/50000000000000) (24999986293871/25000000000000) (104713420803/100000000000000) (13089177601/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(549/1048576) = (549/524288) by norm_num] at h1
  have h2 := trig_dbl (549/524288) (49999972587737/50000000000000) (24999986293871/25000000000000) (104713420803/100000000000000) (13089177601/12500000000000) (49999945175489/50000000000000) (99999890350999/100000000000000) (24999945175489/25000000000000) (49999890350999/50000000000000) (52356681697/25000000000000) (209426726799/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(549/524288) = (549/262144) by norm_num] at h2
  have h3 := trig_dbl (549/262144) (24999945175489/25000000000000) (49999890350999/50000000000000) (52356681697/25000000000000) (209426726799/100000000000000) (12499945175549/12500000000000) (99999561404477/100000000000000) (6249945175549/6250000000000) (49999561404477/50000000000000) (209426267519/50000000000000) (418852535061/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(549/262144) = (549/131072) by norm_num] at h3
  have h4 := trig_dbl (549/131072) (6249945175549/6250000000000) (49999561404477/50000000000000) (209426267519/50000000000000) (418852535061/100000000000000) (49999122812631/50000000000000) (99998245625603/100000000000000) (24999122812631/25000000000000) (49998245625603/50000000000000) (4188488609/500000000000) (837697721849/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(549/131072) = (549/65536) by norm_num] at h4
  have h5 := trig_dbl (549/65536) (24999122812631/25000000000000) (49998245625603/50000000000000) (4188488609/500000000000) (837697721849/100000000000000) (99992982624161/100000000000000) (49996491312763/50000000000000) (49992982624161/50000000000000) (24996491312763/25000000000000) (1675336658171/100000000000000) (1675336658281/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(549/65536) = (549/32768) by norm_num] at h5
  have h6 := trig_dbl (549/32768) (49992982624161/50000000000000) (24996491312763/25000000000000) (1675336658171/100000000000000) (1675336658281/100000000000000) (49985966233193/50000000000000) (49985966235923/50000000000000) (24985966233193/25000000000000) (24985966235923/25000000000000) (1675101528831/50000000000000) (1675101528987/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(549/32768) = (549/16384) by norm_num] at h6
  have h7 := trig_dbl (549/16384) (24985966233193/25000000000000) (24985966235923/25000000000000) (1675101528831/50000000000000) (1675101528987/50000000000000) (99887761377001/100000000000000) (9988776139883/10000000000000) (49887761377001/50000000000000) (4988776139883/5000000000000) (3348322418923/50000000000000) (3348322419601/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(549/16384) = (549/8192) by norm_num] at h7
  have h8 := trig_dbl (549/8192) (49887761377001/50000000000000) (4988776139883/5000000000000) (3348322418923/50000000000000) (3348322419601/50000000000000) (99551549408343/100000000000000) (12443943686933/12500000000000) (49551549408343/50000000000000) (6193943686933/6250000000000) (13363224787879/100000000000000) (13363224796433/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(549/8192) = (549/4096) by norm_num] at h8
  have h9 := trig_dbl (549/4096) (49551549408343/50000000000000) (6193943686933/6250000000000) (13363224787879/100000000000000) (13363224796433/100000000000000) (49107120975349/50000000000000) (98214242296057/100000000000000) (24107120975349/25000000000000) (48214242296057/50000000000000) (5297347946651/20000000000000) (26486739796779/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(549/4096) = (549/2048) by norm_num] at h9
  have h10 := trig_dbl (549/2048) (24107120975349/25000000000000) (48214242296057/50000000000000) (5297347946651/20000000000000) (26486739796779/100000000000000) (92984525075217/100000000000000) (23246131601829/25000000000000) (42984525075217/50000000000000) (10746131601829/12500000000000) (12770380779843/25000000000000) (51081523607781/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(549/2048) = (549/1024) by norm_num] at h10
  have h11 := trig_dbl (549/1024) (42984525075217/50000000000000) (10746131601829/12500000000000) (12770380779843/25000000000000) (51081523607781/100000000000000) (36953387918839/50000000000000) (1478135608369/2000000000000) (11953387918839/25000000000000) (478135608369/1000000000000) (21957150114049/25000000000000) (10978575502223/12500000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(549/1024) = (549/512) by norm_num] at h11
  have h12 := trig_dbl (549/512) (11953387918839/25000000000000) (478135608369/1000000000000) (21957150114049/25000000000000) (10978575502223/12500000000000) (22861357238119/100000000000000) (71441768747/312500000000) (-27138642761881/50000000000000) (-84808231253/156250000000) (8398794652973/10000000000000) (83987966028487/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(549/512) = (549/256) by norm_num] at h12
  exact h12

theorem cs_43 : ((-48353608097087/50000000000000) ≤ Real.cos (6961/2048) ∧ Real.cos (6961/2048) ≤ (-4835360390921/5000000000000)) ∧ ((-12725132748197/50000000000000) ≤ Real.sin (6961/2048) ∧ Real.sin (6961/2048) ≤ (-6362557529927/25000000000000)) := by
  have h0 := trig_base (6961/8388608) (99999965570279/100000000000000) (19999993114057/20000000000000) (8298157693/10000000000000) (10372697117/12500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (6961/8388608) (99999965570279/100000000000000) (19999993114057/20000000000000) (8298157693/10000000000000) (10372697117/12500000000000) (99999931140569/100000000000000) (49999965570291/50000000000000) (49999931140569/50000000000000) (24999965570291/25000000000000) (165963096719/100000000000000) (41490774183/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6961/8388608) = (6961/4194304) by norm_num] at h1
  have h2 := trig_dbl (6961/4194304) (49999931140569/50000000000000) (24999965570291/25000000000000) (165963096719/100000000000000) (41490774183/25000000000000) (19999944912493/20000000000000) (49999862281259/50000000000000) (9999944912493/10000000000000) (24999862281259/25000000000000) (331925736313/100000000000000) (16596286817/5000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6961/4194304) = (6961/2097152) by norm_num] at h2
  have h3 := trig_dbl (6961/2097152) (9999944912493/10000000000000) (24999862281259/25000000000000) (331925736313/100000000000000) (16596286817/5000000000000) (49999449126447/50000000000000) (99998898253107/100000000000000) (24999449126447/25000000000000) (49998898253107/50000000000000) (663847815633/100000000000000) (663847815689/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6961/2097152) = (6961/1048576) by norm_num] at h3
  have h4 := trig_dbl (6961/1048576) (24999449126447/25000000000000) (49998898253107/50000000000000) (663847815633/100000000000000) (663847815689/100000000000000) (99995593060129/100000000000000) (49997796530491/50000000000000) (49995593060129/50000000000000) (24997796530491/25000000000000) (1327666375569/100000000000000) (165958296961/12500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6961/1048576) = (6961/524288) by norm_num] at h4
  have h5 := trig_dbl (6961/524288) (49995593060129/50000000000000) (24997796530491/25000000000000) (1327666375569/100000000000000) (165958296961/12500000000000) (1249779662717/1250000000000) (99982373020773/100000000000000) (624779662717/625000000000) (49982373020773/50000000000000) (1327549356651/50000000000000) (1327549356793/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6961/524288) = (6961/262144) by norm_num] at h5
  have h6 := trig_dbl (6961/262144) (624779662717/625000000000) (49982373020773/50000000000000) (1327549356651/50000000000000) (1327549356793/50000000000000) (4996475224893/5000000000000) (24982376127877/25000000000000) (2496475224893/2500000000000) (12482376127877/12500000000000) (2654162685723/50000000000000) (2654162686189/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6961/262144) = (6961/131072) by norm_num] at h6
  have h7 := trig_dbl (6961/131072) (2496475224893/2500000000000) (12482376127877/12500000000000) (2654162685723/50000000000000) (2654162686189/50000000000000) (12464777097009/12500000000000) (24929554207647/25000000000000) (6214777097009/6250000000000) (12429554207647/12500000000000) (2650420555097/25000000000000) (2650420556287/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6961/131072) = (6961/65536) by norm_num] at h7
  have h8 := trig_dbl (6961/65536) (6214777097009/6250000000000) (12429554207647/12500000000000) (2650420555097/25000000000000) (2650420556287/25000000000000) (98876043175699/100000000000000) (19775208678507/20000000000000) (48876043175699/50000000000000) (9775208678507/10000000000000) (21083869392971/100000000000000) (5270967356389/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6961/65536) = (6961/32768) by norm_num] at h8
  have h9 := trig_dbl (6961/32768) (48876043175699/50000000000000) (9775208678507/10000000000000) (21083869392971/100000000000000) (5270967356389/25000000000000) (95554703860511/100000000000000) (95554704708359/100000000000000) (45554703860511/50000000000000) (45554704708359/50000000000000) (8243968886093/20000000000000) (41219844677041/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6961/32768) = (6961/16384) by norm_num] at h9
  have h10 := trig_dbl (6961/16384) (45554703860511/50000000000000) (45554704708359/50000000000000) (8243968886093/20000000000000) (41219844677041/100000000000000) (41504620876377/50000000000000) (10376155605329/12500000000000) (16504620876377/25000000000000) (4126155605329/6250000000000) (37555156124123/50000000000000) (37555157047741/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6961/16384) = (6961/8192) by norm_num] at h10
  have h11 := trig_dbl (6961/8192) (16504620876377/25000000000000) (4126155605329/6250000000000) (37555156124123/50000000000000) (37555157047741/50000000000000) (4358440164367/10000000000000) (21792204901617/50000000000000) (-641559835633/5000000000000) (-3207795098383/25000000000000) (99173378205087/100000000000000) (99173389927391/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6961/8192) = (6961/4096) by norm_num] at h11
  have h12 := trig_dbl (6961/4096) (-641559835633/5000000000000) (-3207795098383/25000000000000) (99173378205087/100000000000000) (99173389927391/100000000000000) (1646391902913/100000000000000) (164639609079/10000000000000) (-48353608097087/50000000000000) (-4835360390921/5000000000000) (-12725132748197/50000000000000) (-6362557529927/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6961/4096) = (6961/2048) by norm_num] at h12
  exact h12

theorem cs_44 : ((-1617451359113/2500000000000) ≤ Real.cos (2329/1024) ∧ Real.cos (2329/1024) ≤ (-32349019682649/50000000000000)) ∧ ((38125323657473/50000000000000) ≤ Real.sin (2329/1024) ∧ Real.sin (2329/1024) ≤ (4765666665031/6250000000000)) := by
  have h0 := trig_base (2329/4194304) (99999984583379/100000000000000) (99999984583381/100000000000000) (27763842109/50000000000000) (2776384211/5000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2329/4194304) (99999984583379/100000000000000) (99999984583381/100000000000000) (27763842109/50000000000000) (2776384211/5000000000000) (2499999229169/2500000000000) (19999993833353/20000000000000) (1249999229169/1250000000000) (9999993833353/10000000000000) (22211070263/20000000000000) (2776383783/2500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/4194304) = (2329/2097152) by norm_num] at h1
  have h2 := trig_dbl (2329/2097152) (1249999229169/1250000000000) (9999993833353/10000000000000) (22211070263/20000000000000) (2776383783/2500000000000) (49999938333539/50000000000000) (99999876667099/100000000000000) (24999938333539/25000000000000) (49999876667099/50000000000000) (111055282831/50000000000000) (222110565673/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/2097152) = (2329/1048576) by norm_num] at h2
  have h3 := trig_dbl (2329/1048576) (24999938333539/25000000000000) (49999876667099/50000000000000) (111055282831/50000000000000) (222110565673/100000000000000) (2499987666723/2500000000000) (19999901333801/20000000000000) (1249987666723/1250000000000) (9999901333801/10000000000000) (222110017791/50000000000000) (88844007121/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/1048576) = (2329/524288) by norm_num] at h3
  have h4 := trig_dbl (2329/524288) (1249987666723/1250000000000) (9999901333801/10000000000000) (222110017791/50000000000000) (88844007121/20000000000000) (19999605337083/20000000000000) (24999506671439/25000000000000) (9999605337083/10000000000000) (12499506671439/12500000000000) (444215652631/50000000000000) (88843130531/10000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/524288) = (2329/262144) by norm_num] at h4
  have h5 := trig_dbl (2329/262144) (9999605337083/10000000000000) (12499506671439/12500000000000) (444215652631/50000000000000) (88843130531/10000000000000) (49996053448709/50000000000000) (99992106898783/100000000000000) (24996053448709/25000000000000) (49992106898783/50000000000000) (355358496869/20000000000000) (355358496891/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/262144) = (2329/131072) by norm_num] at h5
  have h6 := trig_dbl (2329/131072) (24996053448709/25000000000000) (49992106898783/50000000000000) (355358496869/20000000000000) (355358496891/20000000000000) (49984215040857/50000000000000) (49984215043587/50000000000000) (24984215040857/25000000000000) (24984215043587/25000000000000) (888255998119/25000000000000) (1776511996397/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/131072) = (2329/65536) by norm_num] at h6
  have h7 := trig_dbl (2329/65536) (24984215040857/25000000000000) (24984215043587/25000000000000) (888255998119/25000000000000) (1776511996397/50000000000000) (19974752038649/20000000000000) (3121055006721/3125000000000) (9974752038649/10000000000000) (1558555006721/1562500000000) (7101561237867/100000000000000) (88769515491/1250000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/65536) = (2329/32768) by norm_num] at h7
  have h8 := trig_dbl (2329/32768) (9974752038649/10000000000000) (1558555006721/1562500000000) (7101561237867/100000000000000) (88769515491/1250000000000) (24873919558133/25000000000000) (4974783915981/5000000000000) (12373919558133/12500000000000) (2474783915981/2500000000000) (14167262487/100000000000) (14167262496021/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/32768) = (2329/16384) by norm_num] at h8
  have h9 := trig_dbl (2329/16384) (12373919558133/12500000000000) (2474783915981/2500000000000) (14167262487/100000000000) (14167262496021/100000000000000) (97992886547933/100000000000000) (97992886892773/100000000000000) (47992886547933/50000000000000) (47992886892773/50000000000000) (14024365309847/50000000000000) (28048730686907/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/16384) = (2329/8192) by norm_num] at h9
  have h10 := trig_dbl (2329/8192) (47992886547933/50000000000000) (47992886892773/50000000000000) (14024365309847/50000000000000) (28048730686907/100000000000000) (9213268636811/10000000000000) (92132687692101/100000000000000) (4213268636811/5000000000000) (42132687692101/50000000000000) (2692279092889/5000000000000) (6730697796713/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/8192) = (2329/4096) by norm_num] at h10
  have h11 := trig_dbl (2329/4096) (4213268636811/5000000000000) (42132687692101/50000000000000) (2692279092889/5000000000000) (6730697796713/12500000000000) (3550326521187/5000000000000) (14201306977281/20000000000000) (1050326521187/2500000000000) (4201306977281/10000000000000) (90746360508889/100000000000000) (90746364230023/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/4096) = (2329/2048) by norm_num] at h11
  have h12 := trig_dbl (2329/2048) (1050326521187/2500000000000) (4201306977281/10000000000000) (90746360508889/100000000000000) (90746364230023/100000000000000) (882548640887/5000000000000) (17650980317351/100000000000000) (-1617451359113/2500000000000) (-32349019682649/50000000000000) (38125323657473/50000000000000) (4765666665031/6250000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/2048) = (2329/1024) by norm_num] at h12
  exact h12

theorem cs_45 : ((-44732623003213/50000000000000) ≤ Real.cos (14765/4096) ∧ Real.cos (14765/4096) ≤ (-1397894219793/1562500000000)) ∧ ((-44676311593617/100000000000000) ≤ Real.sin (14765/4096) ∧ Real.sin (14765/4096) ≤ (-44676271489553/100000000000000)) := by
  have h0 := trig_base (14765/16777216) (99999961274489/100000000000000) (781249697457/781250000000) (88006246647/100000000000000) (44003123327/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (14765/16777216) (99999961274489/100000000000000) (781249697457/781250000000) (88006246647/100000000000000) (44003123327/50000000000000) (390624697457/390625000000) (99999922549007/100000000000000) (195312197457/195312500000) (49999922549007/50000000000000) (44003106283/25000000000000) (176012425147/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14765/16777216) = (14765/8388608) by norm_num] at h1
  have h2 := trig_dbl (14765/8388608) (195312197457/195312500000) (49999922549007/50000000000000) (44003106283/25000000000000) (176012425147/100000000000000) (99999690196207/100000000000000) (24999922549067/25000000000000) (49999690196207/50000000000000) (12499922549067/12500000000000) (35202430497/10000000000000) (352024305001/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14765/8388608) = (14765/4194304) by norm_num] at h2
  have h3 := trig_dbl (14765/4194304) (49999690196207/50000000000000) (12499922549067/12500000000000) (35202430497/10000000000000) (352024305001/100000000000000) (99998760788667/100000000000000) (6249922549307/6250000000000) (49998760788667/50000000000000) (3124922549307/3125000000000) (704044247601/100000000000000) (140808849533/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14765/4194304) = (14765/2097152) by norm_num] at h3
  have h4 := trig_dbl (14765/2097152) (49998760788667/50000000000000) (3124922549307/3125000000000) (704044247601/100000000000000) (140808849533/20000000000000) (99995043216093/100000000000000) (49997521608537/50000000000000) (49995043216093/50000000000000) (24997521608537/25000000000000) (1408053596817/100000000000000) (1408053596953/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14765/2097152) = (14765/1048576) by norm_num] at h4
  have h5 := trig_dbl (14765/1048576) (49995043216093/50000000000000) (24997521608537/25000000000000) (1408053596817/100000000000000) (1408053596953/100000000000000) (2499504346179/2500000000000) (24995043462771/25000000000000) (1249504346179/1250000000000) (12495043462771/12500000000000) (2815828016937/100000000000000) (563165603453/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14765/1048576) = (14765/524288) by norm_num] at h5
  have h6 := trig_dbl (14765/524288) (1249504346179/1250000000000) (12495043462771/12500000000000) (2815828016937/100000000000000) (563165603453/20000000000000) (99920711111693/100000000000000) (12490088890923/12500000000000) (49920711111693/50000000000000) (6240088890923/6250000000000) (703677869051/12500000000000) (5629422953507/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14765/524288) = (14765/262144) by norm_num] at h6
  have h7 := trig_dbl (14765/262144) (49920711111693/50000000000000) (6240088890923/6250000000000) (703677869051/12500000000000) (5629422953507/100000000000000) (24920773978971/25000000000000) (99683095978549/100000000000000) (12420773978971/12500000000000) (49683095978549/50000000000000) (11240991877307/100000000000000) (2810247970759/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14765/262144) = (14765/131072) by norm_num] at h7
  have h8 := trig_dbl (14765/131072) (12420773978971/12500000000000) (49683095978549/50000000000000) (11240991877307/100000000000000) (2810247970759/25000000000000) (98736400791477/100000000000000) (98736401040549/100000000000000) (48736400791477/50000000000000) (48736401040549/50000000000000) (5584872776299/25000000000000) (22339491144759/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14765/131072) = (14765/65536) by norm_num] at h8
  have h9 := trig_dbl (14765/65536) (48736400791477/50000000000000) (48736401040549/50000000000000) (5584872776299/25000000000000) (22339491144759/100000000000000) (95009470484299/100000000000000) (9500947145541/10000000000000) (45009470484299/50000000000000) (4500947145541/5000000000000) (21774927839609/50000000000000) (43549855978911/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14765/65536) = (14765/32768) by norm_num] at h9
  have h10 := trig_dbl (14765/32768) (45009470484299/50000000000000) (4500947145541/5000000000000) (21774927839609/50000000000000) (43549855978911/100000000000000) (81034097331079/100000000000000) (16206820165563/20000000000000) (31034097331079/50000000000000) (6206820165563/10000000000000) (78406237751569/100000000000000) (78406239982801/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14765/32768) = (14765/16384) by norm_num] at h10
  have h11 := trig_dbl (14765/16384) (31034097331079/50000000000000) (6206820165563/10000000000000) (78406237751569/100000000000000) (78406239982801/100000000000000) (7704921577239/20000000000000) (963115414191/2500000000000) (-2295078422761/10000000000000) (-286884585809/1250000000000) (24332668137459/25000000000000) (19466137257249/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14765/16384) = (14765/8192) by norm_num] at h11
  have h12 := trig_dbl (14765/8192) (-2295078422761/10000000000000) (-286884585809/1250000000000) (24332668137459/25000000000000) (19466137257249/20000000000000) (5267376996787/100000000000000) (164605780207/3125000000000) (-44732623003213/50000000000000) (-1397894219793/1562500000000) (-44676311593617/100000000000000) (-44676271489553/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14765/8192) = (14765/4096) by norm_num] at h12
  exact h12

theorem cs_46 : ((-3725833293573/6250000000000) ≤ Real.cos (4525/2048) ∧ Real.cos (4525/2048) ≤ (-1192266328729/2000000000000)) ∧ ((1605770805511/2000000000000) ≤ Real.sin (4525/2048) ∧ Real.sin (4525/2048) ≤ (40144279856581/50000000000000)) := by
  have h0 := trig_base (4525/8388608) (12499998181399/12500000000000) (49999992725597/50000000000000) (10788440181/20000000000000) (53942200907/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (4525/8388608) (12499998181399/12500000000000) (49999992725597/50000000000000) (10788440181/20000000000000) (53942200907/100000000000000) (49999985451193/50000000000000) (99999970902391/100000000000000) (24999985451193/25000000000000) (49999970902391/50000000000000) (53942193057/50000000000000) (107884386119/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/8388608) = (4525/4194304) by norm_num] at h1
  have h2 := trig_dbl (4525/4194304) (24999985451193/25000000000000) (49999970902391/50000000000000) (53942193057/50000000000000) (107884386119/100000000000000) (99999883609577/100000000000000) (49999941804799/50000000000000) (49999883609577/50000000000000) (24999941804799/25000000000000) (10788432333/5000000000000) (215768646671/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/4194304) = (4525/2097152) by norm_num] at h2
  have h3 := trig_dbl (4525/2097152) (49999883609577/50000000000000) (24999941804799/25000000000000) (10788432333/5000000000000) (215768646671/100000000000000) (99999534438849/100000000000000) (49999767219467/50000000000000) (49999534438849/50000000000000) (24999767219467/25000000000000) (431536288783/100000000000000) (431536288807/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/2097152) = (4525/1048576) by norm_num] at h3
  have h4 := trig_dbl (4525/1048576) (49999534438849/50000000000000) (24999767219467/25000000000000) (431536288783/100000000000000) (431536288807/100000000000000) (19999627552813/20000000000000) (49999068882203/50000000000000) (9999627552813/10000000000000) (24999068882203/25000000000000) (107883067663/12500000000000) (172612908271/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/1048576) = (4525/524288) by norm_num] at h4
  have h5 := trig_dbl (4525/524288) (9999627552813/10000000000000) (24999068882203/25000000000000) (107883067663/12500000000000) (172612908271/20000000000000) (3124767224843/3125000000000) (99992551196341/100000000000000) (1562267224843/1562500000000) (49992551196341/50000000000000) (345212958683/20000000000000) (172606479353/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/524288) = (4525/262144) by norm_num] at h5
  have h6 := trig_dbl (4525/262144) (1562267224843/1562500000000) (49992551196341/50000000000000) (345212958683/20000000000000) (172606479353/10000000000000) (99970206999291/100000000000000) (6248137937797/6250000000000) (49970206999291/50000000000000) (3123137937797/3125000000000) (138064612081/4000000000000) (3451615302351/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/262144) = (4525/131072) by norm_num] at h6
  have h7 := trig_dbl (4525/131072) (49970206999291/50000000000000) (3123137937797/3125000000000) (138064612081/4000000000000) (3451615302351/100000000000000) (99880863502079/100000000000000) (99880863523911/100000000000000) (49880863502079/50000000000000) (49880863523911/50000000000000) (1724779311241/25000000000000) (689911724637/10000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/131072) = (4525/65536) by norm_num] at h7
  have h8 := trig_dbl (4525/65536) (49880863502079/50000000000000) (49880863523911/50000000000000) (1724779311241/25000000000000) (689911724637/10000000000000) (99524021748521/100000000000000) (49762010917821/50000000000000) (49524021748521/50000000000000) (24762010917821/25000000000000) (2753071404647/20000000000000) (6882678516033/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/65536) = (4525/32768) by norm_num] at h8
  have h9 := trig_dbl (4525/32768) (49524021748521/50000000000000) (24762010917821/25000000000000) (2753071404647/20000000000000) (6882678516033/50000000000000) (98105149205919/100000000000000) (49052574775543/50000000000000) (48105149205919/50000000000000) (24052574775543/25000000000000) (27268633623793/100000000000000) (13634316844629/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/32768) = (4525/16384) by norm_num] at h9
  have h10 := trig_dbl (4525/16384) (48105149205919/50000000000000) (24052574775543/25000000000000) (27268633623793/100000000000000) (13634316844629/50000000000000) (92564215204949/100000000000000) (46282108266647/50000000000000) (42564215204949/50000000000000) (21282108266647/25000000000000) (13117616891141/25000000000000) (26235234033511/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/16384) = (4525/8192) by norm_num] at h10
  have h11 := trig_dbl (4525/8192) (42564215204949/50000000000000) (21282108266647/25000000000000) (13117616891141/25000000000000) (26235234033511/50000000000000) (4529281040033/6250000000000) (36234250581863/50000000000000) (1404281040033/3125000000000) (11234250581863/25000000000000) (17866914186579/20000000000000) (89334574576321/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/8192) = (4525/4096) by norm_num] at h11
  have h12 := trig_dbl (4525/4096) (1404281040033/3125000000000) (11234250581863/25000000000000) (17866914186579/20000000000000) (89334574576321/100000000000000) (2524166706427/12500000000000) (807733671271/4000000000000) (-3725833293573/6250000000000) (-1192266328729/2000000000000) (1605770805511/2000000000000) (40144279856581/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/4096) = (4525/2048) by norm_num] at h12
  exact h12

theorem cs_47 : ((-23396396335987/25000000000000) ≤ Real.cos (14343/4096) ∧ Real.cos (14343/4096) ≤ (-46792787043431/50000000000000)) ∧ ((-35238337478301/100000000000000) ≤ Real.sin (14343/4096) ∧ Real.sin (14343/4096) ≤ (-35238302314677/100000000000000)) := by
  have h0 := trig_base (14343/16777216) (99999963456491/100000000000000) (99999963456497/100000000000000) (667897903/781250000000) (85490931591/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (14343/16777216) (99999963456491/100000000000000) (99999963456497/100000000000000) (667897903/781250000000) (85490931591/100000000000000) (19999985382599/20000000000000) (6249995432063/6250000000000) (9999985382599/10000000000000) (3124995432063/3125000000000) (34196360137/20000000000000) (1709818007/1000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14343/16777216) = (14343/8388608) by norm_num] at h1
  have h2 := trig_dbl (14343/8388608) (9999985382599/10000000000000) (3124995432063/3125000000000) (34196360137/20000000000000) (1709818007/1000000000000) (99999707652193/100000000000000) (49999853826123/50000000000000) (49999707652193/50000000000000) (24999853826123/25000000000000) (85490775377/25000000000000) (341963101539/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14343/8388608) = (14343/4194304) by norm_num] at h2
  have h3 := trig_dbl (14343/4194304) (49999707652193/50000000000000) (24999853826123/25000000000000) (85490775377/25000000000000) (341963101539/100000000000000) (9999883061219/10000000000000) (99998830612403/100000000000000) (4999883061219/5000000000000) (49998830612403/50000000000000) (683922204129/100000000000000) (683922204193/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14343/4194304) = (14343/2097152) by norm_num] at h3
  have h4 := trig_dbl (14343/2097152) (4999883061219/5000000000000) (49998830612403/50000000000000) (683922204129/100000000000000) (683922204193/100000000000000) (49997661251729/50000000000000) (99995322504311/100000000000000) (24997661251729/25000000000000) (49995322504311/50000000000000) (683906208723/50000000000000) (1367812417581/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14343/2097152) = (14343/1048576) by norm_num] at h4
  have h5 := trig_dbl (14343/1048576) (24997661251729/25000000000000) (49995322504311/50000000000000) (683906208723/50000000000000) (1367812417581/100000000000000) (9998129088899/10000000000000) (99981290892403/100000000000000) (4998129088899/5000000000000) (49981290892403/50000000000000) (2735368917377/100000000000000) (547073783539/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14343/1048576) = (14343/524288) by norm_num] at h5
  have h6 := trig_dbl (14343/524288) (4998129088899/5000000000000) (49981290892403/50000000000000) (2735368917377/100000000000000) (547073783539/20000000000000) (99925177557193/100000000000000) (99925177570841/100000000000000) (49925177557193/50000000000000) (49925177570841/50000000000000) (1367172695481/25000000000000) (1093738156587/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14343/524288) = (14343/262144) by norm_num] at h6
  have h7 := trig_dbl (14343/262144) (49925177557193/50000000000000) (49925177570841/50000000000000) (1367172695481/25000000000000) (1093738156587/20000000000000) (99700934164689/100000000000000) (99700934219201/100000000000000) (49700934164689/50000000000000) (49700934219201/50000000000000) (10921014331717/100000000000000) (10921014336723/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14343/262144) = (14343/131072) by norm_num] at h7
  have h8 := trig_dbl (14343/131072) (49700934164689/50000000000000) (49700934219201/50000000000000) (10921014331717/100000000000000) (10921014336723/100000000000000) (9880731427371/10000000000000) (49403657245227/50000000000000) (4880731427371/5000000000000) (24403657245227/25000000000000) (21711384572491/100000000000000) (21711384606257/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14343/131072) = (14343/65536) by norm_num] at h8
  have h9 := trig_dbl (14343/65536) (4880731427371/5000000000000) (24403657245227/25000000000000) (21711384572491/100000000000000) (21711384606257/100000000000000) (95286157064507/100000000000000) (23821539477701/25000000000000) (45286157064507/50000000000000) (11321539477701/12500000000000) (42386974805877/100000000000000) (662296485313/1562500000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14343/65536) = (14343/32768) by norm_num] at h9
  have h10 := trig_dbl (14343/32768) (45286157064507/50000000000000) (11321539477701/12500000000000) (42386974805877/100000000000000) (662296485313/1562500000000) (82033440866847/100000000000000) (20508360983223/25000000000000) (32033440866847/50000000000000) (8008360983223/12500000000000) (76781727941929/100000000000000) (76781729837197/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14343/32768) = (14343/16384) by norm_num] at h10
  have h11 := trig_dbl (14343/16384) (32033440866847/50000000000000) (8008360983223/12500000000000) (76781727941929/100000000000000) (76781729837197/100000000000000) (41045653350791/100000000000000) (4104566120807/10000000000000) (-8954346649209/50000000000000) (-895433879193/5000000000000) (24595829416821/25000000000000) (98383329512413/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14343/16384) = (14343/8192) by norm_num] at h11
  have h12 := trig_dbl (14343/8192) (-8954346649209/50000000000000) (-895433879193/5000000000000) (24595829416821/25000000000000) (98383329512413/100000000000000) (1603603664013/50000000000000) (3207212956569/100000000000000) (-23396396335987/25000000000000) (-46792787043431/50000000000000) (-35238337478301/100000000000000) (-35238302314677/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14343/8192) = (14343/4096) by norm_num] at h12
  exact h12

theorem cs_48 : ((-39117876322229/50000000000000) ≤ Real.cos (5057/2048) ∧ Real.cos (5057/2048) ≤ (-19558935339699/25000000000000)) ∧ ((15570739156121/25000000000000) ≤ Real.sin (5057/2048) ∧ Real.sin (5057/2048) ≤ (15570743843837/25000000000000)) := by
  have h0 := trig_base (5057/8388608) (99999981829113/100000000000000) (19999996365823/20000000000000) (60284134073/100000000000000) (15071033519/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (5057/8388608) (99999981829113/100000000000000) (19999996365823/20000000000000) (60284134073/100000000000000) (15071033519/25000000000000) (99999963658229/100000000000000) (49999981829117/50000000000000) (49999963658229/50000000000000) (24999981829117/25000000000000) (120568246237/100000000000000) (30142061561/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/8388608) = (5057/4194304) by norm_num] at h1
  have h2 := trig_dbl (5057/4194304) (49999963658229/50000000000000) (24999981829117/25000000000000) (120568246237/100000000000000) (30142061561/25000000000000) (12499981829121/12500000000000) (99999854632989/100000000000000) (6249981829121/6250000000000) (49999854632989/50000000000000) (241136317207/100000000000000) (120568158611/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/4194304) = (5057/2097152) by norm_num] at h2
  have h3 := trig_dbl (5057/2097152) (6249981829121/6250000000000) (49999854632989/50000000000000) (241136317207/100000000000000) (120568158611/50000000000000) (99999418532717/100000000000000) (49999709266401/50000000000000) (49999418532717/50000000000000) (24999709266401/25000000000000) (482271232283/100000000000000) (241135616157/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/2097152) = (5057/1048576) by norm_num] at h3
  have h4 := trig_dbl (5057/1048576) (49999418532717/50000000000000) (24999709266401/25000000000000) (482271232283/100000000000000) (241135616157/50000000000000) (12499709268049/12500000000000) (99997674144733/100000000000000) (6249709268049/6250000000000) (49997674144733/50000000000000) (60283202973/6250000000000) (60283202977/6250000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/1048576) = (5057/524288) by norm_num] at h4
  have h5 := trig_dbl (5057/524288) (6249709268049/6250000000000) (49997674144733/50000000000000) (60283202973/6250000000000) (60283202977/6250000000000) (3124709274811/3125000000000) (99990696795317/100000000000000) (1562209274811/1562500000000) (49990696795317/50000000000000) (1928972760719/100000000000000) (1928972760861/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/524288) = (5057/262144) by norm_num] at h5
  have h6 := trig_dbl (5057/262144) (1562209274811/1562500000000) (49990696795317/50000000000000) (1928972760719/100000000000000) (1928972760861/100000000000000) (99962790637793/100000000000000) (99962790643253/100000000000000) (49962790637793/50000000000000) (49962790643253/50000000000000) (771445539239/20000000000000) (1928613848293/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/262144) = (5057/131072) by norm_num] at h6
  have h7 := trig_dbl (5057/131072) (49962790637793/50000000000000) (49962790643253/50000000000000) (771445539239/20000000000000) (1928613848293/50000000000000) (99851217932637/100000000000000) (49925608977231/50000000000000) (49851217932637/50000000000000) (24925608977231/25000000000000) (7708714393091/100000000000000) (1927178598679/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/131072) = (5057/65536) by norm_num] at h7
  have h8 := trig_dbl (5057/65536) (49851217932637/50000000000000) (24925608977231/25000000000000) (7708714393091/100000000000000) (1927178598679/25000000000000) (9940575717469/10000000000000) (99405757261731/100000000000000) (4940575717469/5000000000000) (49405757261731/50000000000000) (15371552047617/100000000000000) (3842888014397/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/65536) = (5057/32768) by norm_num] at h8
  have h9 := trig_dbl (5057/32768) (4940575717469/5000000000000) (49405757261731/50000000000000) (15371552047617/100000000000000) (3842888014397/25000000000000) (97637153680177/100000000000000) (24409288506051/25000000000000) (47637153680177/50000000000000) (11909288506051/12500000000000) (15188863357253/50000000000000) (30377726787731/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/32768) = (5057/16384) by norm_num] at h9
  have h10 := trig_dbl (5057/16384) (47637153680177/50000000000000) (11909288506051/12500000000000) (15188863357253/50000000000000) (30377726787731/100000000000000) (709155753359/781250000000) (9077193774103/10000000000000) (318530753359/390625000000) (4077193774103/5000000000000) (57884337438133/100000000000000) (28942168997847/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/16384) = (5057/8192) by norm_num] at h10
  have h11 := trig_dbl (5057/8192) (318530753359/390625000000) (4077193774103/5000000000000) (57884337438133/100000000000000) (28942168997847/50000000000000) (66494032009921/100000000000000) (33247018143169/50000000000000) (16494032009921/50000000000000) (8247018143169/25000000000000) (94402261052697/100000000000000) (94402264997647/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/8192) = (5057/4096) by norm_num] at h11
  have h12 := trig_dbl (5057/4096) (16494032009921/50000000000000) (8247018143169/25000000000000) (94402261052697/100000000000000) (94402264997647/100000000000000) (10882123677771/100000000000000) (5441064660301/50000000000000) (-39117876322229/50000000000000) (-19558935339699/25000000000000) (15570739156121/25000000000000) (15570743843837/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/4096) = (5057/2048) by norm_num] at h12
  exact h12

theorem cs_49 : ((-17908988336489/25000000000000) ≤ Real.cos (16031/4096) ∧ Real.cos (16031/4096) ≤ (-35817962215039/50000000000000)) ∧ ((-69773170125277/100000000000000) ≤ Real.sin (16031/4096) ∧ Real.sin (16031/4096) ≤ (-69773121286413/100000000000000)) := by
  have h0 := trig_base (16031/16777216) (799999634791/800000000000) (24999988587221/25000000000000) (47776095747/50000000000000) (5972011969/6250000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (16031/16777216) (799999634791/800000000000) (24999988587221/25000000000000) (47776095747/50000000000000) (5972011969/6250000000000) (9999990869777/10000000000000) (99999908697789/100000000000000) (4999990869777/5000000000000) (49999908697789/50000000000000) (95552147873/50000000000000) (191104295767/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16031/16777216) = (16031/8388608) by norm_num] at h1
  have h2 := trig_dbl (16031/8388608) (4999990869777/5000000000000) (49999908697789/50000000000000) (95552147873/50000000000000) (191104295767/100000000000000) (99999634791413/100000000000000) (9999963479149/10000000000000) (49999634791413/50000000000000) (4999963479149/5000000000000) (191103946781/50000000000000) (76441578721/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16031/8388608) = (16031/4194304) by norm_num] at h2
  have h3 := trig_dbl (16031/4194304) (49999634791413/50000000000000) (4999963479149/5000000000000) (191103946781/50000000000000) (76441578721/20000000000000) (99998539170987/100000000000000) (3124954349103/3125000000000) (49998539170987/50000000000000) (1562454349103/1562500000000) (764410203699/100000000000000) (764410203787/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16031/4194304) = (16031/2097152) by norm_num] at h3
  have h4 := trig_dbl (16031/2097152) (49998539170987/50000000000000) (1562454349103/1562500000000) (764410203699/100000000000000) (764410203787/100000000000000) (24998539192327/25000000000000) (19998831354109/20000000000000) (12498539192327/12500000000000) (9998831354109/10000000000000) (1528775740493/100000000000000) (38219393517/2500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16031/2097152) = (16031/1048576) by norm_num] at h4
  have h5 := trig_dbl (16031/1048576) (12498539192327/12500000000000) (9998831354109/10000000000000) (1528775740493/100000000000000) (38219393517/2500000000000) (19995325688593/20000000000000) (49988314223957/50000000000000) (9995325688593/10000000000000) (24988314223957/25000000000000) (764298540353/25000000000000) (3057194161863/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16031/1048576) = (16031/524288) by norm_num] at h5
  have h6 := trig_dbl (16031/524288) (9995325688593/10000000000000) (24988314223957/25000000000000) (764298540353/25000000000000) (3057194161863/100000000000000) (99906535621047/100000000000000) (49953267820417/50000000000000) (49906535621047/50000000000000) (24953267820417/25000000000000) (1222306053463/20000000000000) (6111530268823/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16031/524288) = (16031/262144) by norm_num] at h6
  have h7 := trig_dbl (16031/262144) (49906535621047/50000000000000) (24953267820417/25000000000000) (1222306053463/20000000000000) (6111530268823/100000000000000) (99626491907793/100000000000000) (49813245993397/50000000000000) (49626491907793/50000000000000) (24813245993397/25000000000000) (6100106059697/50000000000000) (12200212127243/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16031/262144) = (16031/131072) by norm_num] at h7
  have h8 := trig_dbl (16031/131072) (49626491907793/50000000000000) (24813245993397/25000000000000) (6100106059697/50000000000000) (12200212127243/100000000000000) (98511547962969/100000000000000) (49255774138307/50000000000000) (48511547962969/50000000000000) (24255774138307/25000000000000) (12109074560329/50000000000000) (24218149174793/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16031/131072) = (16031/65536) by norm_num] at h8
  have h9 := trig_dbl (16031/65536) (48511547962969/50000000000000) (24255774138307/25000000000000) (12109074560329/50000000000000) (24218149174793/100000000000000) (94134811430537/100000000000000) (94134812647771/100000000000000) (44134811430537/50000000000000) (44134812647771/50000000000000) (9398879221129/20000000000000) (46994396514529/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16031/65536) = (16031/32768) by norm_num] at h9
  have h10 := trig_dbl (16031/32768) (44134811430537/50000000000000) (44134812647771/50000000000000) (9398879221129/20000000000000) (46994396514529/100000000000000) (38957631600181/50000000000000) (38957633749077/50000000000000) (13957631600181/25000000000000) (13957633749077/25000000000000) (10370444052073/12500000000000) (10370444428319/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16031/32768) = (16031/16384) by norm_num] at h10
  have h11 := trig_dbl (16031/16384) (13957631600181/25000000000000) (13957633749077/25000000000000) (10370444052073/12500000000000) (10370444428319/12500000000000) (31170476781819/100000000000000) (1558524318987/5000000000000) (-18829523218181/50000000000000) (-941475681013/2500000000000) (46318988034919/50000000000000) (18527598738641/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16031/16384) = (16031/8192) by norm_num] at h11
  have h12 := trig_dbl (16031/8192) (-18829523218181/50000000000000) (-941475681013/2500000000000) (46318988034919/50000000000000) (18527598738641/20000000000000) (7091011663511/50000000000000) (14182037784961/100000000000000) (-17908988336489/25000000000000) (-35817962215039/50000000000000) (-69773170125277/100000000000000) (-69773121286413/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16031/8192) = (16031/4096) by norm_num] at h12
  exact h12

theorem cs_50 : ((-286307433577/312500000000) ≤ Real.cos (11179/4096) ∧ Real.cos (11179/4096) ≤ (-9161836971123/10000000000000)) ∧ ((4007583411859/10000000000000) ≤ Real.sin (11179/4096) ∧ Real.sin (11179/4096) ≤ (8015171616481/20000000000000)) := by
  have h0 := trig_base (11179/16777216) (4999998890043/5000000000000) (99999977800863/100000000000000) (33316013731/50000000000000) (13326405493/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (11179/16777216) (4999998890043/5000000000000) (99999977800863/100000000000000) (33316013731/50000000000000) (13326405493/20000000000000) (24999988900431/25000000000000) (99999955601731/100000000000000) (12499988900431/12500000000000) (49999955601731/50000000000000) (6663201267/5000000000000) (133264025347/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/16777216) = (11179/8388608) by norm_num] at h1
  have h2 := trig_dbl (11179/8388608) (12499988900431/12500000000000) (49999955601731/50000000000000) (6663201267/5000000000000) (133264025347/100000000000000) (49999911203487/50000000000000) (99999822407003/100000000000000) (24999911203487/25000000000000) (49999822407003/50000000000000) (66631953503/25000000000000) (266527814027/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/8388608) = (11179/4194304) by norm_num] at h2
  have h3 := trig_dbl (11179/4194304) (24999911203487/25000000000000) (49999822407003/50000000000000) (66631953503/25000000000000) (266527814027/100000000000000) (99999289629157/100000000000000) (49999644814637/50000000000000) (49999289629157/50000000000000) (24999644814637/25000000000000) (133263433671/25000000000000) (133263433679/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/4194304) = (11179/2097152) by norm_num] at h3
  have h4 := trig_dbl (11179/2097152) (49999289629157/50000000000000) (24999644814637/25000000000000) (133263433671/25000000000000) (133263433679/25000000000000) (99997158536813/100000000000000) (49998579268641/50000000000000) (49997158536813/50000000000000) (24998579268641/25000000000000) (533046161367/50000000000000) (533046161401/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/2097152) = (11179/1048576) by norm_num] at h4
  have h5 := trig_dbl (11179/1048576) (49997158536813/50000000000000) (24998579268641/25000000000000) (533046161367/50000000000000) (533046161401/50000000000000) (1562322413597/1562500000000) (19997726894417/20000000000000) (781072413597/781250000000) (9997726894417/10000000000000) (266507934373/12500000000000) (2132063475141/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/1048576) = (11179/524288) by norm_num] at h5
  have h6 := trig_dbl (11179/524288) (781072413597/781250000000) (9997726894417/10000000000000) (266507934373/12500000000000) (2132063475141/100000000000000) (49977271523921/50000000000000) (99954543055349/100000000000000) (24977271523921/25000000000000) (49954543055349/50000000000000) (426315766873/10000000000000) (852631533841/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/524288) = (11179/262144) by norm_num] at h6
  have h7 := trig_dbl (11179/262144) (24977271523921/25000000000000) (49954543055349/50000000000000) (426315766873/10000000000000) (852631533841/20000000000000) (99818254844747/100000000000000) (99818254874749/100000000000000) (49818254844747/50000000000000) (49818254874749/50000000000000) (2129640932823/25000000000000) (4259281866761/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/262144) = (11179/131072) by norm_num] at h7
  have h8 := trig_dbl (11179/131072) (49818254844747/50000000000000) (49818254874749/50000000000000) (2129640932823/25000000000000) (4259281866761/50000000000000) (49637170315523/50000000000000) (99274340750619/100000000000000) (24637170315523/25000000000000) (49274340750619/50000000000000) (4243799788767/25000000000000) (2121899896217/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/131072) = (11179/65536) by norm_num] at h8
  have h9 := trig_dbl (11179/65536) (24637170315523/25000000000000) (49274340750619/50000000000000) (4243799788767/25000000000000) (2121899896217/12500000000000) (48559212892487/50000000000000) (3884737050253/4000000000000) (23559212892487/25000000000000) (1884737050253/2000000000000) (16728834908933/50000000000000) (1045552185249/3125000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/65536) = (11179/32768) by norm_num] at h9
  have h10 := trig_dbl (11179/32768) (23559212892487/25000000000000) (1884737050253/2000000000000) (16728834908933/50000000000000) (1045552185249/3125000000000) (22201460484541/25000000000000) (8880584371491/10000000000000) (9701460484541/12500000000000) (3880584371491/5000000000000) (63058909290051/100000000000000) (63058910128377/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/32768) = (11179/16384) by norm_num] at h10
  have h11 := trig_dbl (11179/16384) (9701460484541/12500000000000) (3880584371491/5000000000000) (63058909290051/100000000000000) (63058910128377/100000000000000) (6023573474119/10000000000000) (60235740257041/100000000000000) (1023573474119/5000000000000) (10235740257041/50000000000000) (97882162668109/100000000000000) (3915286738039/4000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/16384) = (11179/8192) by norm_num] at h11
  have h12 := trig_dbl (11179/8192) (1023573474119/5000000000000) (10235740257041/50000000000000) (97882162668109/100000000000000) (3915286738039/4000000000000) (26192566423/625000000000) (838163028877/20000000000000) (-286307433577/312500000000) (-9161836971123/10000000000000) (4007583411859/10000000000000) (8015171616481/20000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/8192) = (11179/4096) by norm_num] at h12
  exact h12

theorem cs_51 : ((-18856960159941/50000000000000) ≤ Real.cos (8859/2048) ∧ Real.cos (8859/2048) ≤ (-18856941002447/50000000000000)) ∧ ((-5788480533833/6250000000000) ≤ Real.sin (8859/2048) ∧ Real.sin (8859/2048) ≤ (-92615638308709/100000000000000)) := by
  have h0 := trig_base (8859/16777216) (1562499782169/1562500000000) (49999993029409/50000000000000) (1650117261/3125000000000) (26401876177/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (8859/16777216) (1562499782169/1562500000000) (49999993029409/50000000000000) (1650117261/3125000000000) (26401876177/50000000000000) (99999972117633/100000000000000) (49999986058819/50000000000000) (49999972117633/50000000000000) (24999986058819/25000000000000) (105607489981/100000000000000) (52803744993/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/16777216) = (8859/8388608) by norm_num] at h1
  have h2 := trig_dbl (8859/8388608) (49999972117633/50000000000000) (24999986058819/25000000000000) (105607489981/100000000000000) (52803744993/50000000000000) (99999888470563/100000000000000) (12499986058823/12500000000000) (49999888470563/50000000000000) (6249986058823/6250000000000) (105607431089/50000000000000) (211214862189/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/8388608) = (8859/4194304) by norm_num] at h2
  have h3 := trig_dbl (8859/4194304) (49999888470563/50000000000000) (6249986058823/6250000000000) (105607431089/50000000000000) (211214862189/100000000000000) (99999553882749/100000000000000) (49999776941417/50000000000000) (49999553882749/50000000000000) (24999776941417/25000000000000) (422428782089/100000000000000) (13200899441/3125000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/4194304) = (8859/2097152) by norm_num] at h3
  have h4 := trig_dbl (8859/2097152) (49999553882749/50000000000000) (24999776941417/25000000000000) (422428782089/100000000000000) (13200899441/3125000000000) (24999553884739/25000000000000) (99998215539297/100000000000000) (12499553884739/12500000000000) (49998215539297/50000000000000) (844850026067/100000000000000) (168970005223/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/2097152) = (8859/1048576) by norm_num] at h4
  have h5 := trig_dbl (8859/1048576) (12499553884739/12500000000000) (49998215539297/50000000000000) (844850026067/100000000000000) (168970005223/20000000000000) (24998215570799/25000000000000) (99992862284561/100000000000000) (12498215570799/12500000000000) (49992862284561/50000000000000) (337927949611/20000000000000) (422409937041/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/1048576) = (8859/524288) by norm_num] at h5
  have h6 := trig_dbl (8859/524288) (12498215570799/12500000000000) (49992862284561/50000000000000) (337927949611/20000000000000) (422409937041/25000000000000) (12496431396333/12500000000000) (24992862794031/25000000000000) (6246431396333/6250000000000) (12492862794031/12500000000000) (3378797089309/100000000000000) (168939854481/5000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/524288) = (8859/262144) by norm_num] at h6
  have h7 := trig_dbl (8859/262144) (6246431396333/6250000000000) (12492862794031/12500000000000) (3378797089309/100000000000000) (168939854481/5000000000000) (49942918642041/50000000000000) (9988583730591/10000000000000) (24942918642041/25000000000000) (4988583730591/5000000000000) (6753735750559/100000000000000) (84421696899/1250000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/262144) = (8859/131072) by norm_num] at h7
  have h8 := trig_dbl (8859/131072) (24942918642041/25000000000000) (4988583730591/5000000000000) (6753735750559/100000000000000) (84421696899/1250000000000) (24885967615339/25000000000000) (99543870548469/100000000000000) (12385967615339/12500000000000) (49543870548469/50000000000000) (6738315254241/50000000000000) (1684578814637/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/131072) = (8859/65536) by norm_num] at h8
  have h9 := trig_dbl (8859/65536) (12385967615339/12500000000000) (49543870548469/50000000000000) (6738315254241/50000000000000) (1684578814637/12500000000000) (6136487750729/6250000000000) (98183804356939/100000000000000) (3011487750729/3125000000000) (48183804356939/50000000000000) (26707377446711/100000000000000) (26707377510743/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/65536) = (8859/32768) by norm_num] at h9
  have h10 := trig_dbl (8859/32768) (3011487750729/3125000000000) (48183804356939/50000000000000) (26707377446711/100000000000000) (26707377510743/100000000000000) (92867158761377/100000000000000) (92867160092311/100000000000000) (42867158761377/50000000000000) (42867160092311/50000000000000) (25737260811157/50000000000000) (51474522114583/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/32768) = (8859/16384) by norm_num] at h10
  have h11 := trig_dbl (8859/16384) (42867158761377/50000000000000) (42867160092311/50000000000000) (25737260811157/50000000000000) (51474522114583/100000000000000) (18375933002731/25000000000000) (73503736575193/100000000000000) (5875933002731/12500000000000) (23503736575193/50000000000000) (44131329810993/50000000000000) (44131331603221/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/16384) = (8859/8192) by norm_num] at h11
  have h12 := trig_dbl (8859/8192) (5875933002731/12500000000000) (23503736575193/50000000000000) (44131329810993/50000000000000) (44131331603221/50000000000000) (22097016737653/100000000000000) (22097025319843/100000000000000) (-27902983262347/50000000000000) (-27902974680157/50000000000000) (41490037966531/50000000000000) (5186255963573/6250000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/8192) = (8859/4096) by norm_num] at h12
  have h13 := trig_dbl (8859/4096) (-27902983262347/50000000000000) (-27902974680157/50000000000000) (41490037966531/50000000000000) (5186255963573/6250000000000) (31143039840059/100000000000000) (31143058997553/100000000000000) (-18856960159941/50000000000000) (-18856941002447/50000000000000) (-5788480533833/6250000000000) (-92615638308709/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8859/4096) = (8859/2048) by norm_num] at h13
  exact h13

theorem cs_52 : ((-3088810934259/3125000000000) ≤ Real.cos (3061/1024) ∧ Real.cos (3061/1024) ≤ (-24710486480279/25000000000000)) ∧ ((3034922800279/20000000000000) ≤ Real.sin (3061/1024) ∧ Real.sin (3061/1024) ≤ (189683015313/1250000000000)) := by
  have h0 := trig_base (3061/4194304) (99999973369649/100000000000000) (99999973369653/100000000000000) (72979920583/100000000000000) (72979920587/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (3061/4194304) (99999973369649/100000000000000) (99999973369653/100000000000000) (72979920583/100000000000000) (72979920587/100000000000000) (19999989347861/20000000000000) (49999973369657/50000000000000) (9999989347861/10000000000000) (24999973369657/25000000000000) (18244975287/12500000000000) (29191960461/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/4194304) = (3061/2097152) by norm_num] at h1
  have h2 := trig_dbl (3061/2097152) (9999989347861/10000000000000) (24999973369657/25000000000000) (18244975287/12500000000000) (29191960461/20000000000000) (99999786957333/100000000000000) (9999978695737/10000000000000) (49999786957333/50000000000000) (4999978695737/5000000000000) (58383858727/20000000000000) (145959646827/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/2097152) = (3061/1048576) by norm_num] at h2
  have h3 := trig_dbl (3061/1048576) (49999786957333/50000000000000) (4999978695737/5000000000000) (58383858727/20000000000000) (145959646827/50000000000000) (99999147831147/100000000000000) (24413854451/24414062500) (49999147831147/50000000000000) (12206823201/12207031250) (583836099619/100000000000000) (291918049829/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/1048576) = (3061/524288) by norm_num] at h3
  have h4 := trig_dbl (3061/524288) (49999147831147/50000000000000) (12206823201/12207031250) (583836099619/100000000000000) (291918049829/50000000000000) (19999318270727/20000000000000) (12499573919279/12500000000000) (9999318270727/10000000000000) (6249573919279/6250000000000) (14595653727/1250000000000) (583826149121/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/524288) = (3061/262144) by norm_num] at h4
  have h5 := trig_dbl (3061/262144) (9999318270727/10000000000000) (6249573919279/6250000000000) (14595653727/1250000000000) (583826149121/50000000000000) (49993182939647/50000000000000) (99986365881683/100000000000000) (24993182939647/25000000000000) (49986365881683/50000000000000) (2335145391769/100000000000000) (1167572695981/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/262144) = (3061/131072) by norm_num] at h5
  have h6 := trig_dbl (3061/131072) (24993182939647/25000000000000) (49986365881683/50000000000000) (2335145391769/100000000000000) (1167572695981/50000000000000) (19989094190549/20000000000000) (999454709623/1000000000000) (9989094190549/10000000000000) (499454709623/500000000000) (1167254319343/25000000000000) (2334508638991/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/131072) = (3061/65536) by norm_num] at h6
  have h7 := trig_dbl (3061/65536) (9989094190549/10000000000000) (499454709623/500000000000) (1167254319343/25000000000000) (2334508638991/50000000000000) (99782002747659/100000000000000) (99782002785839/100000000000000) (49782002747659/50000000000000) (49782002785839/50000000000000) (9327850672193/100000000000000) (4663925337599/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/65536) = (3061/32768) by norm_num] at h7
  have h8 := trig_dbl (3061/32768) (49782002747659/50000000000000) (49782002785839/50000000000000) (9327850672193/100000000000000) (4663925337599/50000000000000) (99129911902717/100000000000000) (24782478013693/25000000000000) (49129911902717/50000000000000) (12282478013693/12500000000000) (9287181755857/50000000000000) (2321795441493/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/32768) = (3061/16384) by norm_num] at h8
  have h9 := trig_dbl (3061/16384) (49129911902717/50000000000000) (12282478013693/12500000000000) (9287181755857/50000000000000) (2321795441493/12500000000000) (96549929742749/100000000000000) (48274965170193/50000000000000) (46549929742749/50000000000000) (23274965170193/25000000000000) (36502273719181/100000000000000) (36502273871911/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/16384) = (3061/8192) by norm_num] at h9
  have h10 := trig_dbl (3061/8192) (46549929742749/50000000000000) (23274965170193/25000000000000) (36502273719181/100000000000000) (36502273871911/100000000000000) (43337919181097/50000000000000) (5417240036737/6250000000000) (18337919181097/25000000000000) (2292240036737/3125000000000) (33983565541569/50000000000000) (33983566120063/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/8192) = (3061/4096) by norm_num] at h10
  have h11 := trig_dbl (3061/4096) (18337919181097/25000000000000) (2292240036737/3125000000000) (33983565541569/50000000000000) (33983566120063/50000000000000) (53804684782791/100000000000000) (26902345656423/50000000000000) (3804684782791/50000000000000) (1902345656423/25000000000000) (1557969695967/1562500000000) (9971006828993/10000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/4096) = (3061/2048) by norm_num] at h11
  have h12 := trig_dbl (3061/2048) (3804684782791/50000000000000) (1902345656423/25000000000000) (1557969695967/1562500000000) (9971006828993/10000000000000) (36189065741/6250000000000) (289513519721/50000000000000) (-3088810934259/3125000000000) (-24710486480279/25000000000000) (3034922800279/20000000000000) (189683015313/1250000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3061/2048) = (3061/1024) by norm_num] at h12
  exact h12

theorem cs_53 : ((254010857671/10000000000000) ≤ Real.cos (9703/2048) ∧ Real.cos (9703/2048) ≤ (1270080248021/50000000000000)) ∧ ((-99967762941461/100000000000000) ≤ Real.sin (9703/2048) ∧ Real.sin (9703/2048) ≤ (-12495962504969/12500000000000)) := by
  have h0 := trig_base (9703/16777216) (99999983275917/100000000000000) (1249999790949/1250000000000) (144585959/250000000000) (57834383603/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (9703/16777216) (99999983275917/100000000000000) (1249999790949/1250000000000) (144585959/250000000000) (57834383603/100000000000000) (24999991637959/25000000000000) (99999966551843/100000000000000) (12499991637959/12500000000000) (49999966551843/50000000000000) (23133749571/20000000000000) (57834373931/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/16777216) = (9703/8388608) by norm_num] at h1
  have h2 := trig_dbl (9703/8388608) (12499991637959/12500000000000) (49999966551843/50000000000000) (23133749571/20000000000000) (57834373931/50000000000000) (24999966551847/25000000000000) (99999866207417/100000000000000) (12499966551847/12500000000000) (49999866207417/50000000000000) (231337340953/100000000000000) (28917167621/12500000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/8388608) = (9703/4194304) by norm_num] at h2
  have h3 := trig_dbl (9703/4194304) (12499966551847/12500000000000) (49999866207417/50000000000000) (231337340953/100000000000000) (28917167621/12500000000000) (24999866207567/25000000000000) (19999892966077/20000000000000) (12499866207567/12500000000000) (9999892966077/10000000000000) (28917090241/6250000000000) (28917090243/6250000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/4194304) = (9703/2097152) by norm_num] at h3
  have h4 := trig_dbl (9703/2097152) (12499866207567/12500000000000) (9999892966077/10000000000000) (28917090241/6250000000000) (28917090243/6250000000000) (6249866208283/6250000000000) (99997859332997/100000000000000) (3124866208283/3125000000000) (49997859332997/50000000000000) (925336983359/100000000000000) (462668491713/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/2097152) = (9703/1048576) by norm_num] at h4
  have h5 := trig_dbl (9703/1048576) (3124866208283/3125000000000) (49997859332997/50000000000000) (925336983359/100000000000000) (462668491713/50000000000000) (9999143751341/10000000000000) (99991437515287/100000000000000) (4999143751341/5000000000000) (49991437515287/50000000000000) (925297366583/50000000000000) (1850594733319/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/1048576) = (9703/524288) by norm_num] at h5
  have h6 := trig_dbl (9703/524288) (4999143751341/5000000000000) (49991437515287/50000000000000) (925297366583/50000000000000) (1850594733319/100000000000000) (99965752986287/100000000000000) (49982876496897/50000000000000) (49965752986287/50000000000000) (24982876496897/25000000000000) (925138909657/25000000000000) (1850277819537/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/524288) = (9703/262144) by norm_num] at h6
  have h7 := trig_dbl (9703/262144) (49965752986287/50000000000000) (24982876496897/25000000000000) (925138909657/25000000000000) (1850277819537/50000000000000) (19972611771893/20000000000000) (49931529444737/50000000000000) (9972611771893/10000000000000) (24931529444737/25000000000000) (7396041958067/100000000000000) (7396041960071/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/262144) = (9703/131072) by norm_num] at h7
  have h8 := trig_dbl (9703/131072) (9972611771893/10000000000000) (24931529444737/25000000000000) (7396041958067/100000000000000) (7396041960071/100000000000000) (49726492776449/50000000000000) (99452985672607/100000000000000) (24726492776449/25000000000000) (49452985672607/50000000000000) (7375785509643/50000000000000) (7375785516081/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/131072) = (9703/65536) by norm_num] at h8
  have h9 := trig_dbl (9703/65536) (24726492776449/25000000000000) (49452985672607/50000000000000) (7375785509643/50000000000000) (7375785516081/50000000000000) (19564782240761/20000000000000) (97823911677403/100000000000000) (9564782240761/10000000000000) (47823911677403/50000000000000) (29180369139971/100000000000000) (29180369236079/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/65536) = (9703/32768) by norm_num] at h9
  have h10 := trig_dbl (9703/32768) (9564782240761/10000000000000) (47823911677403/50000000000000) (29180369139971/100000000000000) (29180369236079/100000000000000) (91485059313177/100000000000000) (45742530562561/50000000000000) (41485059313177/50000000000000) (20742530562561/25000000000000) (6977596913221/12500000000000) (5582077604241/10000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/32768) = (9703/16384) by norm_num] at h10
  have h11 := trig_dbl (9703/16384) (41485059313177/50000000000000) (20742530562561/25000000000000) (6977596913221/12500000000000) (5582077604241/10000000000000) (8605050731089/12500000000000) (13768082372441/20000000000000) (2355050731089/6250000000000) (3768082372441/10000000000000) (23157281744673/25000000000000) (18525826449369/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/16384) = (9703/8192) by norm_num] at h11
  have h12 := trig_dbl (9703/8192) (2355050731089/6250000000000) (3768082372441/10000000000000) (23157281744673/25000000000000) (18525826449369/20000000000000) (14198435701767/100000000000000) (14198444765501/100000000000000) (-35801564298233/50000000000000) (-35801555234499/50000000000000) (69806813827617/100000000000000) (69806840078769/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/8192) = (9703/4096) by norm_num] at h12
  have h13 := trig_dbl (9703/4096) (-35801564298233/50000000000000) (-35801555234499/50000000000000) (69806813827617/100000000000000) (69806840078769/100000000000000) (10254010857671/20000000000000) (51270080248021/100000000000000) (254010857671/10000000000000) (1270080248021/50000000000000) (-99967762941461/100000000000000) (-12495962504969/12500000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9703/4096) = (9703/2048) by norm_num] at h13
  exact h13

theorem cs_54 : ((-780544894373/781250000000) ≤ Real.cos (6521/2048) ∧ Real.cos (6521/2048) ≤ (-3122179537869/3125000000000)) ∧ ((-849536638959/20000000000000) ≤ Real.sin (6521/2048) ∧ Real.sin (6521/2048) ≤ (-2123826473063/50000000000000)) := by
  have h0 := trig_base (6521/8388608) (3999998791411/4000000000000) (312499905579/312500000000) (19434092471/25000000000000) (77736369889/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (6521/8388608) (3999998791411/4000000000000) (312499905579/312500000000) (19434092471/25000000000000) (77736369889/100000000000000) (99999939570559/100000000000000) (9999993957057/10000000000000) (49999939570559/50000000000000) (4999993957057/5000000000000) (19434086599/12500000000000) (155472692803/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6521/8388608) = (6521/4194304) by norm_num] at h1
  have h2 := trig_dbl (6521/4194304) (49999939570559/50000000000000) (4999993957057/5000000000000) (19434086599/12500000000000) (155472692803/100000000000000) (49999879141191/50000000000000) (99999758282427/100000000000000) (24999879141191/25000000000000) (49999758282427/50000000000000) (155472504889/50000000000000) (310945009801/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6521/4194304) = (6521/2097152) by norm_num] at h2
  have h3 := trig_dbl (6521/2097152) (24999879141191/25000000000000) (49999758282427/50000000000000) (155472504889/50000000000000) (310945009801/100000000000000) (19999806626373/20000000000000) (49999516566023/50000000000000) (9999806626373/10000000000000) (24999516566023/25000000000000) (485849229/78125000000) (38867938323/6250000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6521/2097152) = (6521/1048576) by norm_num] at h3
  have h4 := trig_dbl (6521/1048576) (9999806626373/10000000000000) (24999516566023/25000000000000) (485849229/78125000000) (38867938323/6250000000000) (99996132564853/100000000000000) (49998066282789/50000000000000) (49996132564853/50000000000000) (24998066282789/25000000000000) (124374997493/10000000000000) (155468746879/12500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6521/1048576) = (6521/524288) by norm_num] at h4
  have h5 := trig_dbl (6521/524288) (49996132564853/50000000000000) (24998066282789/25000000000000) (124374997493/10000000000000) (155468746879/12500000000000) (49992265428847/50000000000000) (49992265430297/50000000000000) (24992265428847/25000000000000) (24992265430297/25000000000000) (497461508993/20000000000000) (1243653772603/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6521/524288) = (6521/262144) by norm_num] at h5
  have h6 := trig_dbl (6521/262144) (24992265428847/25000000000000) (24992265430297/25000000000000) (497461508993/20000000000000) (1243653772603/50000000000000) (1998762660051/2000000000000) (99938133014147/100000000000000) (998762660051/1000000000000) (49938133014147/50000000000000) (994615205871/20000000000000) (2486538015063/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6521/262144) = (6521/131072) by norm_num] at h6
  have h7 := trig_dbl (6521/131072) (998762660051/1000000000000) (49938133014147/50000000000000) (994615205871/20000000000000) (2486538015063/50000000000000) (49876342555607/50000000000000) (49876342578773/50000000000000) (24876342555607/25000000000000) (24876342578773/25000000000000) (2483461321857/25000000000000) (2483461322819/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6521/131072) = (6521/65536) by norm_num] at h7
  have h8 := trig_dbl (6521/65536) (24876342555607/25000000000000) (24876342578773/25000000000000) (2483461321857/25000000000000) (2483461322819/25000000000000) (6188324189439/6250000000000) (24753296803859/25000000000000) (3063324189439/3125000000000) (12253296803859/12500000000000) (4942354765289/25000000000000) (9884709543613/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6521/65536) = (6521/32768) by norm_num] at h8
  have h9 := trig_dbl (6521/32768) (3063324189439/3125000000000) (12253296803859/12500000000000) (4942354765289/25000000000000) (9884709543613/50000000000000) (3843668004701/4000000000000) (12011462605077/12500000000000) (1843668004701/2000000000000) (5761462605077/6250000000000) (7751697871513/20000000000000) (7751697910901/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6521/32768) = (6521/16384) by norm_num] at h9
  have h10 := trig_dbl (6521/16384) (1843668004701/2000000000000) (5761462605077/6250000000000) (7751697871513/20000000000000) (7751697910901/20000000000000) (42488896394477/50000000000000) (42488897727617/50000000000000) (17488896394477/25000000000000) (17488897727617/25000000000000) (35728893369543/50000000000000) (4466111763951/6250000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6521/16384) = (6521/8192) by norm_num] at h10
  have h11 := trig_dbl (6521/8192) (17488896394477/25000000000000) (17488897727617/25000000000000) (35728893369543/50000000000000) (4466111763951/6250000000000) (1223445988387/2500000000000) (6117230874541/12500000000000) (-26554011613/1250000000000) (-132769125459/6250000000000) (2499435657717/2500000000000) (24994359001551/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6521/8192) = (6521/4096) by norm_num] at h11
  have h12 := trig_dbl (6521/4096) (-26554011613/1250000000000) (-132769125459/6250000000000) (2499435657717/2500000000000) (24994359001551/25000000000000) (705105627/1562500000000) (2820462131/6250000000000) (-780544894373/781250000000) (-3122179537869/3125000000000) (-849536638959/20000000000000) (-2123826473063/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6521/4096) = (6521/2048) by norm_num] at h12
  exact h12

theorem cs_55 : ((820132364909/2500000000000) ≤ Real.cos (20671/4096) ∧ Real.cos (20671/4096) ≤ (512583447761/1562500000000)) ∧ ((-47232976593921/50000000000000) ≤ Real.sin (20671/4096) ∧ Real.sin (20671/4096) ≤ (-944658952977/1000000000000)) := by
  have h0 := trig_base (20671/33554432) (199999962049/200000000000) (99999981024503/100000000000000) (6160437671/10000000000000) (7700547089/12500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (20671/33554432) (199999962049/200000000000) (99999981024503/100000000000000) (6160437671/10000000000000) (7700547089/12500000000000) (99999962049003/100000000000000) (9999996204901/10000000000000) (49999962049003/50000000000000) (4999996204901/5000000000000) (3080218251/2500000000000) (24641746009/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20671/33554432) = (20671/16777216) by norm_num] at h1
  have h2 := trig_dbl (20671/16777216) (49999962049003/50000000000000) (4999996204901/5000000000000) (3080218251/2500000000000) (24641746009/20000000000000) (99999848196069/100000000000000) (49999924098049/50000000000000) (49999848196069/50000000000000) (24999924098049/25000000000000) (61604318261/25000000000000) (49283454611/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20671/16777216) = (20671/8388608) by norm_num] at h2
  have h3 := trig_dbl (20671/8388608) (49999848196069/50000000000000) (24999924098049/25000000000000) (61604318261/25000000000000) (49283454611/20000000000000) (99999392785197/100000000000000) (49999696392657/50000000000000) (49999392785197/50000000000000) (24999696392657/25000000000000) (492833049803/100000000000000) (246416524913/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20671/8388608) = (20671/4194304) by norm_num] at h3
  have h4 := trig_dbl (20671/4194304) (49999392785197/50000000000000) (24999696392657/25000000000000) (492833049803/100000000000000) (246416524913/50000000000000) (6249848197221/6250000000000) (19999514231201/20000000000000) (3124848197221/3125000000000) (9999514231201/10000000000000) (197130825877/20000000000000) (492827064717/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20671/4194304) = (20671/2097152) by norm_num] at h4
  have h5 := trig_dbl (20671/2097152) (3124848197221/3125000000000) (9999514231201/10000000000000) (197130825877/20000000000000) (492827064717/50000000000000) (19998056971623/20000000000000) (12498785607499/12500000000000) (9998056971623/10000000000000) (6248785607499/6250000000000) (985606249373/50000000000000) (123200781179/6250000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20671/2097152) = (20671/1048576) by norm_num] at h5
  have h6 := trig_dbl (20671/1048576) (9998056971623/10000000000000) (6248785607499/6250000000000) (985606249373/50000000000000) (123200781179/6250000000000) (99961143207819/100000000000000) (49980571607663/50000000000000) (49961143207819/50000000000000) (24980571607663/25000000000000) (3941658973127/100000000000000) (492707371689/12500000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20671/1048576) = (20671/524288) by norm_num] at h6
  have h7 := trig_dbl (20671/524288) (49961143207819/50000000000000) (24980571607663/25000000000000) (3941658973127/100000000000000) (492707371689/12500000000000) (99844633225287/100000000000000) (99844633255293/100000000000000) (49844633225287/50000000000000) (49844633255293/50000000000000) (7877191537311/100000000000000) (1575438307853/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20671/524288) = (20671/262144) by norm_num] at h7
  have h8 := trig_dbl (20671/262144) (49844633225287/50000000000000) (49844633255293/50000000000000) (7877191537311/100000000000000) (1575438307853/20000000000000) (19875899690907/20000000000000) (99379498574187/100000000000000) (9875899690907/10000000000000) (49379498574187/50000000000000) (1963178615113/12500000000000) (3141085786851/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20671/262144) = (20671/131072) by norm_num] at h8
  have h9 := trig_dbl (20671/131072) (9875899690907/10000000000000) (49379498574187/50000000000000) (1963178615113/12500000000000) (3141085786851/20000000000000) (12191674338107/12500000000000) (48766697588763/50000000000000) (5941674338107/6250000000000) (23766697588763/25000000000000) (31021048125103/100000000000000) (15510524113321/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20671/131072) = (20671/65536) by norm_num] at h9
  have h10 := trig_dbl (20671/65536) (5941674338107/6250000000000) (23766697588763/25000000000000) (31021048125103/100000000000000) (15510524113321/50000000000000) (18075388897341/20000000000000) (18075389256823/20000000000000) (8075388897341/10000000000000) (8075389256823/10000000000000) (29490714493777/50000000000000) (58981429767123/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20671/65536) = (20671/32768) by norm_num] at h10
  have h11 := trig_dbl (20671/32768) (8075388897341/10000000000000) (8075389256823/10000000000000) (29490714493777/50000000000000) (58981429767123/100000000000000) (32605952921649/50000000000000) (65211911649213/100000000000000) (7605952921649/25000000000000) (15211911649213/50000000000000) (2381489883977/2500000000000) (47629800429349/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20671/32768) = (20671/16384) by norm_num] at h11
  have h12 := trig_dbl (20671/16384) (7605952921649/25000000000000) (15211911649213/50000000000000) (2381489883977/2500000000000) (47629800429349/50000000000000) (4628041587707/50000000000000) (9256090240939/100000000000000) (-20371958412293/25000000000000) (-40743909759061/50000000000000) (57963199810919/100000000000000) (57963225280073/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20671/16384) = (20671/8192) by norm_num] at h12
  have h13 := trig_dbl (20671/8192) (-20371958412293/25000000000000) (-40743909759061/50000000000000) (57963199810919/100000000000000) (57963225280073/100000000000000) (3320132364909/5000000000000) (2075083447761/3125000000000) (820132364909/2500000000000) (512583447761/1562500000000) (-47232976593921/50000000000000) (-944658952977/1000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20671/8192) = (20671/4096) by norm_num] at h13
  exact h13

theorem cs_56 : ((-2462846921559/2500000000000) ≤ Real.cos (13575/4096) ∧ Real.cos (13575/4096) ≤ (-12314233883163/12500000000000)) ∧ ((-17176065563291/100000000000000) ≤ Real.sin (13575/4096) ∧ Real.sin (13575/4096) ≤ (-17176030062091/100000000000000)) := by
  have h0 := trig_base (13575/16777216) (49999983632591/50000000000000) (24999991816297/25000000000000) (80913296451/100000000000000) (10114162057/12500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (13575/16777216) (49999983632591/50000000000000) (24999991816297/25000000000000) (80913296451/100000000000000) (10114162057/12500000000000) (49999967265187/50000000000000) (99999934530387/100000000000000) (24999967265187/25000000000000) (49999934530387/50000000000000) (20228317491/12500000000000) (161826539939/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13575/16777216) = (13575/8388608) by norm_num] at h1
  have h2 := trig_dbl (13575/8388608) (24999967265187/25000000000000) (49999934530387/50000000000000) (20228317491/12500000000000) (161826539939/100000000000000) (99999738121667/100000000000000) (2499993453043/2500000000000) (49999738121667/50000000000000) (1249993453043/1250000000000) (323652656067/100000000000000) (32365265609/10000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13575/8388608) = (13575/4194304) by norm_num] at h2
  have h3 := trig_dbl (13575/4194304) (49999738121667/50000000000000) (1249993453043/1250000000000) (323652656067/100000000000000) (32365265609/10000000000000) (99998952489411/100000000000000) (12499869061203/12500000000000) (49998952489411/50000000000000) (6249869061203/6250000000000) (647301921829/100000000000000) (161825480469/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13575/4194304) = (13575/2097152) by norm_num] at h3
  have h4 := trig_dbl (13575/2097152) (49998952489411/50000000000000) (6249869061203/6250000000000) (647301921829/100000000000000) (161825480469/25000000000000) (19999162000307/20000000000000) (24998952500597/25000000000000) (9999162000307/10000000000000) (12498952500597/12500000000000) (1294576721433/100000000000000) (1294576721533/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13575/2097152) = (13575/1048576) by norm_num] at h4
  have h5 := trig_dbl (13575/1048576) (9999162000307/10000000000000) (12498952500597/12500000000000) (1294576721433/100000000000000) (1294576721533/100000000000000) (99983240708383/100000000000000) (24995810177949/25000000000000) (49983240708383/50000000000000) (12495810177949/12500000000000) (1294468235943/50000000000000) (647234118033/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13575/1048576) = (13575/524288) by norm_num] at h5
  have h6 := trig_dbl (13575/524288) (49983240708383/50000000000000) (12495810177949/12500000000000) (1294468235943/50000000000000) (647234118033/25000000000000) (49966487034243/50000000000000) (49966487041067/50000000000000) (24966487034243/25000000000000) (24966487041067/25000000000000) (5176137394119/100000000000000) (1035227478993/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13575/524288) = (13575/262144) by norm_num] at h6
  have h7 := trig_dbl (13575/262144) (24966487034243/25000000000000) (24966487041067/25000000000000) (5176137394119/100000000000000) (1035227478993/20000000000000) (99732075972963/100000000000000) (99732076027483/100000000000000) (49732075972963/50000000000000) (49732076027483/50000000000000) (5169198685509/50000000000000) (2067679475107/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13575/262144) = (13575/131072) by norm_num] at h7
  have h8 := trig_dbl (13575/131072) (49732075972963/50000000000000) (49732076027483/50000000000000) (5169198685509/50000000000000) (2067679475107/20000000000000) (49465587611611/50000000000000) (49465587720067/50000000000000) (24465587611611/25000000000000) (24465587720067/25000000000000) (4113199707953/20000000000000) (10282999285649/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13575/131072) = (13575/65536) by norm_num] at h8
  have h9 := trig_dbl (13575/65536) (24465587611611/25000000000000) (24465587720067/25000000000000) (4113199707953/20000000000000) (10282999285649/50000000000000) (47885198174513/50000000000000) (95770397198127/100000000000000) (22885198174513/25000000000000) (45770397198127/50000000000000) (4025273912759/10000000000000) (161010957471/400000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13575/65536) = (13575/32768) by norm_num] at h9
  have h10 := trig_dbl (13575/32768) (22885198174513/25000000000000) (45770397198127/50000000000000) (4025273912759/10000000000000) (161010957471/400000000000) (83797167277877/100000000000000) (83797170386973/100000000000000) (33797167277877/50000000000000) (33797170386973/50000000000000) (73695352960149/100000000000000) (14739070953397/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13575/32768) = (13575/16384) by norm_num] at h10
  have h11 := trig_dbl (13575/16384) (33797167277877/50000000000000) (33797170386973/50000000000000) (73695352960149/100000000000000) (14739070953397/20000000000000) (45689940640351/100000000000000) (11422487261661/25000000000000) (-4310059359649/50000000000000) (-1077512738339/12500000000000) (99627766863853/100000000000000) (99627778471529/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13575/16384) = (13575/8192) by norm_num] at h11
  have h12 := trig_dbl (13575/8192) (-4310059359649/50000000000000) (-1077512738339/12500000000000) (99627766863853/100000000000000) (99627778471529/100000000000000) (37153078441/5000000000000) (185766116837/25000000000000) (-2462846921559/2500000000000) (-12314233883163/12500000000000) (-17176065563291/100000000000000) (-17176030062091/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13575/8192) = (13575/4096) by norm_num] at h12
  exact h12

theorem cs_57 : ((25719510187073/50000000000000) ≤ Real.cos (21515/4096) ∧ Real.cos (21515/4096) ≤ (6429882568327/12500000000000)) ∧ ((-17151127739479/20000000000000) ≤ Real.sin (21515/4096) ∧ Real.sin (21515/4096) ≤ (-8575558419847/10000000000000)) := by
  have h0 := trig_base (21515/33554432) (99999979443321/100000000000000) (24999994860831/25000000000000) (32059846111/50000000000000) (2564787689/4000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (21515/33554432) (99999979443321/100000000000000) (24999994860831/25000000000000) (32059846111/50000000000000) (2564787689/4000000000000) (49999979443323/50000000000000) (99999958886653/100000000000000) (24999979443323/25000000000000) (49999958886653/50000000000000) (64119679041/50000000000000) (128239358089/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21515/33554432) = (21515/16777216) by norm_num] at h1
  have h2 := trig_dbl (21515/16777216) (24999979443323/25000000000000) (49999958886653/50000000000000) (64119679041/50000000000000) (128239358089/100000000000000) (99999835546651/100000000000000) (2499995888667/2500000000000) (49999835546651/50000000000000) (1249995888667/1250000000000) (256478505269/100000000000000) (51295701057/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21515/16777216) = (21515/8388608) by norm_num] at h2
  have h3 := trig_dbl (21515/8388608) (49999835546651/50000000000000) (1249995888667/1250000000000) (256478505269/100000000000000) (51295701057/20000000000000) (19999868437537/20000000000000) (49999671093901/50000000000000) (9999868437537/10000000000000) (24999671093901/25000000000000) (128238830847/25000000000000) (512955323421/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21515/8388608) = (21515/4194304) by norm_num] at h3
  have h4 := trig_dbl (21515/4194304) (9999868437537/10000000000000) (24999671093901/25000000000000) (128238830847/25000000000000) (512955323421/100000000000000) (6249835548003/6250000000000) (99997368768517/100000000000000) (3124835548003/3125000000000) (49997368768517/50000000000000) (512948574821/50000000000000) (64118571857/6250000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21515/4194304) = (21515/2097152) by norm_num] at h4
  have h5 := trig_dbl (21515/2097152) (3124835548003/3125000000000) (49997368768517/50000000000000) (512948574821/50000000000000) (64118571857/6250000000000) (99989475349127/100000000000000) (24997368837751/25000000000000) (49989475349127/50000000000000) (12497368837751/12500000000000) (2051686324349/100000000000000) (2051686324509/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21515/2097152) = (21515/1048576) by norm_num] at h5
  have h6 := trig_dbl (21515/1048576) (49989475349127/50000000000000) (12497368837751/12500000000000) (2051686324349/100000000000000) (2051686324509/100000000000000) (99957905827239/100000000000000) (49978952917373/50000000000000) (49957905827239/50000000000000) (24978952917373/25000000000000) (4102508917407/100000000000000) (2051254458941/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21515/1048576) = (21515/524288) by norm_num] at h6
  have h7 := trig_dbl (21515/524288) (49957905827239/50000000000000) (24978952917373/25000000000000) (4102508917407/100000000000000) (2051254458941/50000000000000) (99831694185731/100000000000000) (49915847107867/50000000000000) (49831694185731/50000000000000) (24915847107867/25000000000000) (8198110166049/100000000000000) (8198110168231/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21515/524288) = (21515/262144) by norm_num] at h7
  have h8 := trig_dbl (21515/262144) (49831694185731/50000000000000) (24915847107867/25000000000000) (8198110166049/100000000000000) (8198110168231/100000000000000) (12415988727101/12500000000000) (99327909936417/100000000000000) (6165988727101/6250000000000) (49327909936417/50000000000000) (16341028747819/100000000000000) (2042628595251/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21515/262144) = (21515/131072) by norm_num] at h8
  have h9 := trig_dbl (21515/131072) (6165988727101/6250000000000) (49327909936417/50000000000000) (16341028747819/100000000000000) (2042628595251/12500000000000) (19465941495161/20000000000000) (97329707947811/100000000000000) (9465941495161/10000000000000) (47329707947811/50000000000000) (32242751695451/100000000000000) (3224275180163/10000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21515/131072) = (21515/65536) by norm_num] at h9
  have h10 := trig_dbl (21515/65536) (9465941495161/10000000000000) (47329707947811/50000000000000) (32242751695451/100000000000000) (3224275180163/10000000000000) (8960404838981/10000000000000) (22401012544251/25000000000000) (3960404838981/5000000000000) (9901012544251/12500000000000) (15260400059607/25000000000000) (61041601048197/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21515/65536) = (21515/32768) by norm_num] at h10
  have h11 := trig_dbl (21515/32768) (3960404838981/5000000000000) (9901012544251/12500000000000) (15260400059607/25000000000000) (61041601048197/100000000000000) (980300405539/1562500000000) (62739231616907/100000000000000) (199050405539/781250000000) (12739231616907/50000000000000) (19339955917073/20000000000000) (96699785231899/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21515/32768) = (21515/16384) by norm_num] at h11
  have h12 := trig_dbl (21515/16384) (199050405539/781250000000) (12739231616907/50000000000000) (19339955917073/20000000000000) (96699785231899/100000000000000) (1622878779197/25000000000000) (6491520887569/100000000000000) (-10877121220803/12500000000000) (-43508479112431/50000000000000) (12318803418879/25000000000000) (49275238454973/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21515/16384) = (21515/8192) by norm_num] at h12
  have h13 := trig_dbl (21515/8192) (-10877121220803/12500000000000) (-43508479112431/50000000000000) (12318803418879/25000000000000) (49275238454973/100000000000000) (75719510187073/100000000000000) (18929882568327/25000000000000) (25719510187073/50000000000000) (6429882568327/12500000000000) (-17151127739479/20000000000000) (-8575558419847/10000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21515/8192) = (21515/4096) by norm_num] at h13
  exact h13

theorem cs_58 : ((-6213967913529/6250000000000) ≤ Real.cos (3327/1024) ∧ Real.cos (3327/1024) ≤ (-24855870869671/25000000000000)) ∧ ((-85779601479/800000000000) ≤ Real.sin (3327/1024) ∧ Real.sin (3327/1024) ≤ (-2144483990929/20000000000000)) := by
  have h0 := trig_base (3327/4194304) (99999968540209/100000000000000) (49999984270107/50000000000000) (39660926473/50000000000000) (79321852951/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (3327/4194304) (99999968540209/100000000000000) (49999984270107/50000000000000) (39660926473/50000000000000) (79321852951/100000000000000) (99999937080427/100000000000000) (49999968540219/50000000000000) (49999937080427/50000000000000) (24999968540219/25000000000000) (158643655983/100000000000000) (79321827997/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/4194304) = (3327/2097152) by norm_num] at h1
  have h2 := trig_dbl (3327/2097152) (49999937080427/50000000000000) (24999968540219/25000000000000) (158643655983/100000000000000) (79321827997/50000000000000) (49999874160933/50000000000000) (99999748321911/100000000000000) (24999874160933/25000000000000) (49999748321911/50000000000000) (158643456347/50000000000000) (317286912717/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/2097152) = (3327/1048576) by norm_num] at h2
  have h3 := trig_dbl (3327/1048576) (24999874160933/25000000000000) (49999748321911/50000000000000) (158643456347/50000000000000) (317286912717/100000000000000) (99998993289997/100000000000000) (49999496645089/50000000000000) (49998993289997/50000000000000) (24999496645089/25000000000000) (31728531561/5000000000000) (158642657817/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/1048576) = (3327/524288) by norm_num] at h3
  have h4 := trig_dbl (3327/524288) (49998993289997/50000000000000) (24999496645089/25000000000000) (31728531561/5000000000000) (158642657817/25000000000000) (49997986600263/50000000000000) (99995973201251/100000000000000) (24997986600263/25000000000000) (49995973201251/50000000000000) (253823141859/20000000000000) (1269115709397/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/524288) = (3327/262144) by norm_num] at h4
  have h5 := trig_dbl (3327/262144) (24997986600263/25000000000000) (49995973201251/50000000000000) (253823141859/20000000000000) (1269115709397/100000000000000) (24995973362677/25000000000000) (99983893453609/100000000000000) (12495973362677/12500000000000) (49983893453609/50000000000000) (2538026999611/100000000000000) (634506749963/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/262144) = (3327/131072) by norm_num] at h5
  have h6 := trig_dbl (3327/131072) (12495973362677/12500000000000) (49983893453609/50000000000000) (2538026999611/100000000000000) (634506749963/25000000000000) (99935584179669/100000000000000) (9993558419127/10000000000000) (49935584179669/50000000000000) (4993558419127/5000000000000) (5074418844943/100000000000000) (126860471143/2500000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/131072) = (3327/65536) by norm_num] at h6
  have h7 := trig_dbl (3327/65536) (49935584179669/50000000000000) (4993558419127/5000000000000) (5074418844943/100000000000000) (126860471143/2500000000000) (1558476604603/1562500000000) (99742502740937/100000000000000) (777226604603/781250000000) (49742502740937/50000000000000) (10135762775781/100000000000000) (10135762779689/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/65536) = (3327/32768) by norm_num] at h7
  have h8 := trig_dbl (3327/32768) (777226604603/781250000000) (49742502740937/50000000000000) (10135762775781/100000000000000) (10135762779689/100000000000000) (98972662972859/100000000000000) (19794532631457/20000000000000) (48972662972859/50000000000000) (9794532631457/10000000000000) (20167128287441/100000000000000) (20167128314007/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/32768) = (3327/16384) by norm_num] at h8
  have h9 := trig_dbl (3327/16384) (48972662972859/50000000000000) (9794532631457/10000000000000) (20167128287441/100000000000000) (20167128314007/100000000000000) (95932868746129/100000000000000) (23983217367169/25000000000000) (45932868746129/50000000000000) (11483217367169/12500000000000) (790110381401/2000000000000) (7901103854173/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/16384) = (3327/8192) by norm_num] at h9
  have h10 := trig_dbl (3327/8192) (45932868746129/50000000000000) (11483217367169/12500000000000) (790110381401/2000000000000) (7901103854173/20000000000000) (21098284312491/25000000000000) (42196569952529/50000000000000) (8598284312491/12500000000000) (17196569952529/25000000000000) (18146018221923/25000000000000) (72584074398437/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/8192) = (3327/4096) by norm_num] at h10
  have h11 := trig_dbl (3327/4096) (8598284312491/12500000000000) (17196569952529/25000000000000) (18146018221923/25000000000000) (72584074398437/100000000000000) (23657757797897/50000000000000) (11828880725289/25000000000000) (-1342242202103/25000000000000) (-671119274711/12500000000000) (99855759239511/100000000000000) (12481971128323/12500000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/4096) = (3327/2048) by norm_num] at h11
  have h12 := trig_dbl (3327/2048) (-1342242202103/25000000000000) (-671119274711/12500000000000) (99855759239511/100000000000000) (12481971128323/12500000000000) (36032086471/12500000000000) (144129130329/50000000000000) (-6213967913529/6250000000000) (-24855870869671/25000000000000) (-85779601479/800000000000) (-2144483990929/20000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3327/2048) = (3327/1024) by norm_num] at h12
  exact h12

theorem cs_59 : ((21173354428901/50000000000000) ≤ Real.cos (21093/4096) ∧ Real.cos (21093/4096) ≤ (21173376072623/50000000000000)) ∧ ((-45295582438713/50000000000000) ≤ Real.sin (21093/4096) ∧ Real.sin (21093/4096) ≤ (-1415486073161/1562500000000)) := by
  have h0 := trig_base (21093/33554432) (99999980241819/100000000000000) (49999990120911/50000000000000) (62862034471/100000000000000) (31431017237/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (21093/33554432) (99999980241819/100000000000000) (49999990120911/50000000000000) (62862034471/100000000000000) (31431017237/50000000000000) (99999960483641/100000000000000) (1562499382557/1562500000000) (49999960483641/50000000000000) (781249382557/781250000000) (125724044101/100000000000000) (31431011027/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21093/33554432) = (21093/16777216) by norm_num] at h1
  have h2 := trig_dbl (21093/16777216) (49999960483641/50000000000000) (781249382557/781250000000) (125724044101/100000000000000) (31431011027/25000000000000) (49999920967313/50000000000000) (19999968386931/20000000000000) (24999920967313/25000000000000) (9999968386931/10000000000000) (10057915579/4000000000000) (25144788949/10000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21093/16777216) = (21093/8388608) by norm_num] at h2
  have h3 := trig_dbl (21093/8388608) (24999920967313/25000000000000) (9999968386931/10000000000000) (10057915579/4000000000000) (25144788949/10000000000000) (99999367739503/100000000000000) (4999968386981/5000000000000) (49999367739503/50000000000000) (2499968386981/2500000000000) (502894189141/100000000000000) (502894189173/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21093/8388608) = (21093/4194304) by norm_num] at h3
  have h4 := trig_dbl (21093/4194304) (49999367739503/50000000000000) (2499968386981/2500000000000) (502894189141/100000000000000) (502894189173/100000000000000) (49998735487001/50000000000000) (99997470974471/100000000000000) (24998735487001/25000000000000) (49997470974471/50000000000000) (251443914969/25000000000000) (125721957493/12500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21093/4194304) = (21093/2097152) by norm_num] at h4
  have h5 := trig_dbl (21093/2097152) (24998735487001/25000000000000) (49997470974471/50000000000000) (251443914969/25000000000000) (125721957493/12500000000000) (49994942075923/50000000000000) (99989884153723/100000000000000) (24994942075923/25000000000000) (49989884153723/50000000000000) (50286239361/2500000000000) (502862393649/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21093/2097152) = (21093/1048576) by norm_num] at h5
  have h6 := trig_dbl (21093/1048576) (24994942075923/25000000000000) (49989884153723/50000000000000) (50286239361/2500000000000) (502862393649/25000000000000) (99959540700599/100000000000000) (49979770354053/50000000000000) (49959540700599/50000000000000) (24979770354053/25000000000000) (4022085248141/100000000000000) (804417049721/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21093/1048576) = (21093/524288) by norm_num] at h6
  have h7 := trig_dbl (21093/524288) (49959540700599/50000000000000) (24979770354053/25000000000000) (4022085248141/100000000000000) (804417049721/20000000000000) (6239889267537/6250000000000) (99838228310597/100000000000000) (3114889267537/3125000000000) (49838228310597/50000000000000) (8037661266231/100000000000000) (8037661268367/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21093/524288) = (21093/262144) by norm_num] at h7
  have h8 := trig_dbl (21093/262144) (3114889267537/3125000000000) (49838228310597/50000000000000) (8037661266231/100000000000000) (8037661268367/100000000000000) (6209622495371/6250000000000) (97025351607/97656250000) (3084622495371/3125000000000) (48197226607/48828125000) (16023311881139/100000000000000) (3204662379009/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21093/262144) = (21093/131072) by norm_num] at h8
  have h9 := trig_dbl (21093/131072) (3084622495371/3125000000000) (48197226607/48828125000) (16023311881139/100000000000000) (3204662379009/20000000000000) (19486506882967/20000000000000) (97432534887181/100000000000000) (9486506882967/10000000000000) (47432534887181/50000000000000) (63265111397/200000000000) (3163255580263/10000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21093/131072) = (21093/65536) by norm_num] at h9
  have h10 := trig_dbl (21093/65536) (9486506882967/10000000000000) (47432534887181/50000000000000) (63265111397/200000000000) (3163255580263/10000000000000) (4499690642029/5000000000000) (44996907316473/50000000000000) (1999690642029/2500000000000) (19996907316473/25000000000000) (60016491471931/100000000000000) (30008246133579/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21093/65536) = (21093/32768) by norm_num] at h10
  have h11 := trig_dbl (21093/32768) (1999690642029/2500000000000) (19996907316473/25000000000000) (60016491471931/100000000000000) (30008246133579/50000000000000) (63980202621093/100000000000000) (31990104177889/50000000000000) (13980202621093/50000000000000) (6990104177889/25000000000000) (48005766545533/50000000000000) (19202307733219/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21093/32768) = (21093/16384) by norm_num] at h11
  have h12 := trig_dbl (21093/16384) (13980202621093/50000000000000) (6990104177889/25000000000000) (48005766545533/50000000000000) (19202307733219/20000000000000) (488615163317/6250000000000) (7817849026839/100000000000000) (-2636384836683/3125000000000) (-42182150973161/50000000000000) (10738085492599/20000000000000) (26845226302217/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21093/16384) = (21093/8192) by norm_num] at h12
  have h13 := trig_dbl (21093/8192) (-2636384836683/3125000000000) (-42182150973161/50000000000000) (10738085492599/20000000000000) (26845226302217/50000000000000) (71173354428901/100000000000000) (71173376072623/100000000000000) (21173354428901/50000000000000) (21173376072623/50000000000000) (-45295582438713/50000000000000) (-1415486073161/1562500000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21093/8192) = (21093/4096) by norm_num] at h13
  exact h13

theorem cs_60 : ((-47729749061019/50000000000000) ≤ Real.cos (14107/4096) ∧ Real.cos (14107/4096) ≤ (-47729744223141/50000000000000)) ∧ ((-14895352863681/50000000000000) ≤ Real.sin (14107/4096) ∧ Real.sin (14107/4096) ≤ (-1191626817441/4000000000000)) := by
  have h0 := trig_base (14107/16777216) (99999964649173/100000000000000) (99999964649179/100000000000000) (84084262473/100000000000000) (1051053281/1250000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (14107/16777216) (99999964649173/100000000000000) (99999964649179/100000000000000) (84084262473/100000000000000) (1051053281/1250000000000) (49999964649179/50000000000000) (99999929298371/100000000000000) (24999964649179/25000000000000) (49999929298371/50000000000000) (168168465497/100000000000000) (21021058189/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14107/16777216) = (14107/8388608) by norm_num] at h1
  have h2 := trig_dbl (14107/8388608) (24999964649179/25000000000000) (49999929298371/50000000000000) (168168465497/100000000000000) (21021058189/12500000000000) (99999717193631/100000000000000) (24999929298421/25000000000000) (49999717193631/50000000000000) (12499929298421/12500000000000) (168168227701/50000000000000) (336336455433/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14107/8388608) = (14107/4194304) by norm_num] at h2
  have h3 := trig_dbl (14107/4194304) (49999717193631/50000000000000) (12499929298421/12500000000000) (168168227701/50000000000000) (336336455433/100000000000000) (99998868777723/100000000000000) (6249929298621/6250000000000) (49998868777723/50000000000000) (3124929298621/3125000000000) (4204181913/625000000000) (21020909567/3125000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14107/4194304) = (14107/2097152) by norm_num] at h3
  have h4 := trig_dbl (14107/2097152) (49998868777723/50000000000000) (3124929298621/3125000000000) (4204181913/625000000000) (21020909567/3125000000000) (49997737581039/50000000000000) (99995475162931/100000000000000) (24997737581039/25000000000000) (49995475162931/50000000000000) (336326943657/25000000000000) (1345307774763/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14107/2097152) = (14107/1048576) by norm_num] at h4
  have h5 := trig_dbl (14107/1048576) (24997737581039/25000000000000) (49995475162931/50000000000000) (336326943657/25000000000000) (1345307774763/100000000000000) (49990950733639/50000000000000) (99981901470691/100000000000000) (24990950733639/25000000000000) (49981901470691/50000000000000) (269037205727/10000000000000) (2690372057587/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14107/1048576) = (14107/524288) by norm_num] at h5
  have h6 := trig_dbl (14107/524288) (24990950733639/25000000000000) (49981901470691/50000000000000) (269037205727/10000000000000) (2690372057587/100000000000000) (99927618971387/100000000000000) (19985523797007/20000000000000) (49927618971387/50000000000000) (9985523797007/10000000000000) (5378796443071/100000000000000) (5378796444073/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14107/524288) = (14107/262144) by norm_num] at h6
  have h7 := trig_dbl (14107/262144) (49927618971387/50000000000000) (9985523797007/10000000000000) (5378796443071/100000000000000) (5378796444073/100000000000000) (311595892019/312500000000) (49855342750297/50000000000000) (155345892019/156250000000) (24855342750297/25000000000000) (2685504993343/25000000000000) (1074201997831/10000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14107/262144) = (14107/131072) by norm_num] at h7
  have h8 := trig_dbl (14107/131072) (155345892019/156250000000) (24855342750297/25000000000000) (2685504993343/25000000000000) (1074201997831/10000000000000) (24711522475191/25000000000000) (98846090117559/100000000000000) (12211522475191/12500000000000) (48846090117559/50000000000000) (2669965879759/12500000000000) (4271945414263/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14107/131072) = (14107/65536) by norm_num] at h8
  have h9 := trig_dbl (14107/65536) (12211522475191/12500000000000) (48846090117559/50000000000000) (2669965879759/12500000000000) (4271945414263/20000000000000) (4771880997187/5000000000000) (23859405197727/25000000000000) (2271880997187/2500000000000) (11359405197727/12500000000000) (41733565886297/100000000000000) (41733566136477/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14107/65536) = (14107/32768) by norm_num] at h9
  have h10 := trig_dbl (14107/32768) (2271880997187/2500000000000) (11359405197727/12500000000000) (41733565886297/100000000000000) (41733566136477/100000000000000) (8258309224607/10000000000000) (16516619065107/20000000000000) (3258309224607/5000000000000) (6516619065107/10000000000000) (75850956225543/100000000000000) (75850958094461/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14107/32768) = (14107/16384) by norm_num] at h10
  have h11 := trig_dbl (14107/16384) (3258309224607/5000000000000) (6516619065107/10000000000000) (75850956225543/100000000000000) (75850958094461/100000000000000) (10616579003159/25000000000000) (42466324039717/100000000000000) (-1883420996841/12500000000000) (-7533675960283/50000000000000) (98858348145979/100000000000000) (3954334397/4000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14107/16384) = (14107/8192) by norm_num] at h11
  have h12 := trig_dbl (14107/8192) (-1883420996841/12500000000000) (-7533675960283/50000000000000) (98858348145979/100000000000000) (3954334397/4000000000) (2270250938981/100000000000000) (2270255776859/100000000000000) (-47729749061019/50000000000000) (-47729744223141/50000000000000) (-14895352863681/50000000000000) (-1191626817441/4000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14107/8192) = (14107/4096) by norm_num] at h12
  exact h12

theorem cs_61 : ((33948220559173/50000000000000) ≤ Real.cos (22359/4096) ∧ Real.cos (22359/4096) ≤ (33948237107263/50000000000000)) ∧ ((-36708563496393/50000000000000) ≤ Real.sin (22359/4096) ∧ Real.sin (22359/4096) ≤ (-36708537922929/50000000000000)) := by
  have h0 := trig_base (22359/33554432) (49999988899437/50000000000000) (99999977798877/100000000000000) (33317503847/50000000000000) (66635007697/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (22359/33554432) (49999988899437/50000000000000) (99999977798877/100000000000000) (33317503847/50000000000000) (66635007697/100000000000000) (12499994449719/12500000000000) (99999955597759/100000000000000) (6249994449719/6250000000000) (49999955597759/50000000000000) (666349929/500000000000) (133269985807/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22359/33554432) = (22359/16777216) by norm_num] at h1
  have h2 := trig_dbl (22359/16777216) (6249994449719/6250000000000) (49999955597759/50000000000000) (666349929/500000000000) (133269985807/100000000000000) (49999911195543/50000000000000) (19999964478223/20000000000000) (24999911195543/25000000000000) (9999964478223/10000000000000) (2665397349/1000000000000) (53307946983/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22359/16777216) = (22359/8388608) by norm_num] at h2
  have h3 := trig_dbl (22359/8388608) (24999911195543/25000000000000) (9999964478223/10000000000000) (2665397349/1000000000000) (53307946983/20000000000000) (19999857913121/20000000000000) (49999644782861/50000000000000) (9999857913121/10000000000000) (24999644782861/25000000000000) (266538788103/50000000000000) (533077576237/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22359/8388608) = (22359/4194304) by norm_num] at h3
  have h4 := trig_dbl (22359/4194304) (9999857913121/10000000000000) (24999644782861/25000000000000) (266538788103/50000000000000) (533077576237/100000000000000) (6249822392663/6250000000000) (99997158283077/100000000000000) (3124822392663/3125000000000) (49997158283077/50000000000000) (533070001873/50000000000000) (1066140003811/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22359/4194304) = (22359/2097152) by norm_num] at h4
  have h5 := trig_dbl (22359/2097152) (3124822392663/3125000000000) (49997158283077/50000000000000) (533070001873/50000000000000) (1066140003811/100000000000000) (49994316726723/50000000000000) (99988633455323/100000000000000) (24994316726723/25000000000000) (49988633455323/50000000000000) (533039705187/25000000000000) (2132158820899/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22359/2097152) = (22359/1048576) by norm_num] at h5
  have h6 := trig_dbl (22359/1048576) (24994316726723/25000000000000) (49988633455323/50000000000000) (533039705187/25000000000000) (2132158820899/100000000000000) (99954538981719/100000000000000) (49977269494613/50000000000000) (49954538981719/50000000000000) (24977269494613/25000000000000) (1065837057549/25000000000000) (4263348230659/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22359/1048576) = (22359/524288) by norm_num] at h6
  have h7 := trig_dbl (22359/524288) (49954538981719/50000000000000) (24977269494613/25000000000000) (1065837057549/25000000000000) (4263348230659/100000000000000) (99818238595043/100000000000000) (19963647725009/20000000000000) (49818238595043/50000000000000) (9963647725009/10000000000000) (4259471907159/50000000000000) (340757752661/4000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22359/524288) = (22359/262144) by norm_num] at h7
  have h8 := trig_dbl (22359/262144) (49818238595043/50000000000000) (9963647725009/10000000000000) (4259471907159/50000000000000) (340757752661/4000000000000) (19854855173701/20000000000000) (49637137994039/50000000000000) (9854855173701/10000000000000) (24637137994039/25000000000000) (8487975510389/50000000000000) (84879755177/500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22359/262144) = (22359/131072) by norm_num] at h8
  have h9 := trig_dbl (22359/131072) (9854855173701/10000000000000) (24637137994039/25000000000000) (8487975510389/50000000000000) (84879755177/500000000000) (97118170494621/100000000000000) (24279542741493/25000000000000) (47118170494621/50000000000000) (11779542741493/12500000000000) (33459107749121/100000000000000) (522798560299/1562500000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22359/131072) = (22359/65536) by norm_num] at h9
  have h10 := trig_dbl (22359/65536) (47118170494621/50000000000000) (11779542741493/12500000000000) (33459107749121/100000000000000) (522798560299/1562500000000) (44402439815203/50000000000000) (88804881407143/100000000000000) (19402439815203/25000000000000) (38804881407143/50000000000000) (63061277740839/100000000000000) (63061278579027/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22359/65536) = (22359/32768) by norm_num] at h10
  have h11 := trig_dbl (22359/32768) (19402439815203/25000000000000) (38804881407143/50000000000000) (63061277740839/100000000000000) (63061278579027/100000000000000) (60232747325211/100000000000000) (30116376420449/50000000000000) (10232747325211/50000000000000) (5116376420449/25000000000000) (48941705841457/50000000000000) (48941708732839/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22359/32768) = (22359/16384) by norm_num] at h11
  have h12 := trig_dbl (22359/16384) (10232747325211/50000000000000) (5116376420449/25000000000000) (48941705841457/50000000000000) (48941708732839/50000000000000) (130886397277/3125000000000) (4188369228117/100000000000000) (-1431613602723/1562500000000) (-45811630771883/50000000000000) (20032324381617/50000000000000) (40064672725949/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22359/16384) = (22359/8192) by norm_num] at h12
  have h13 := trig_dbl (22359/8192) (-1431613602723/1562500000000) (-45811630771883/50000000000000) (20032324381617/50000000000000) (40064672725949/100000000000000) (83948220559173/100000000000000) (83948237107263/100000000000000) (33948220559173/50000000000000) (33948237107263/50000000000000) (-36708563496393/50000000000000) (-36708537922929/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22359/8192) = (22359/4096) by norm_num] at h13
  exact h13

theorem cs_62 : ((-11349627787953/12500000000000) ≤ Real.cos (14639/4096) ∧ Real.cos (14639/4096) ≤ (-9079700722049/10000000000000)) ∧ ((-41903504184671/100000000000000) ≤ Real.sin (14639/4096) ∧ Real.sin (14639/4096) ≤ (-41903463965641/100000000000000)) := by
  have h0 := trig_base (14639/16777216) (24999990483153/25000000000000) (99999961932619/100000000000000) (87255228411/100000000000000) (43627614209/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (14639/16777216) (24999990483153/25000000000000) (99999961932619/100000000000000) (87255228411/100000000000000) (43627614209/50000000000000) (49999961932619/50000000000000) (99999923865253/100000000000000) (24999961932619/25000000000000) (49999923865253/50000000000000) (17451039039/10000000000000) (34902078081/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14639/16777216) = (14639/8388608) by norm_num] at h1
  have h2 := trig_dbl (14639/8388608) (24999961932619/25000000000000) (49999923865253/50000000000000) (17451039039/10000000000000) (34902078081/20000000000000) (99999695461183/100000000000000) (24999923865311/25000000000000) (49999695461183/50000000000000) (12499923865311/12500000000000) (349020249327/100000000000000) (174510124679/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14639/8388608) = (14639/4194304) by norm_num] at h2
  have h3 := trig_dbl (14639/4194304) (49999695461183/50000000000000) (12499923865311/12500000000000) (349020249327/100000000000000) (174510124679/50000000000000) (99998781848441/100000000000000) (49999390924343/50000000000000) (49998781848441/50000000000000) (24999390924343/25000000000000) (139607249409/20000000000000) (698036247109/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14639/4194304) = (14639/2097152) by norm_num] at h3
  have h4 := trig_dbl (14639/2097152) (49998781848441/50000000000000) (24999390924343/25000000000000) (139607249409/20000000000000) (698036247109/100000000000000) (99995127453119/100000000000000) (999951274541/1000000000000) (49995127453119/50000000000000) (499951274541/500000000000) (349009620383/25000000000000) (349009620417/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14639/2097152) = (14639/1048576) by norm_num] at h4
  have h5 := trig_dbl (14639/1048576) (49995127453119/50000000000000) (499951274541/500000000000) (349009620383/25000000000000) (349009620417/25000000000000) (3124390961317/3125000000000) (99980510766069/100000000000000) (1561890961317/1562500000000) (49980510766069/50000000000000) (1395902436273/50000000000000) (2791804872873/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14639/1048576) = (14639/524288) by norm_num] at h5
  have h6 := trig_dbl (14639/524288) (1561890961317/1562500000000) (49980510766069/50000000000000) (1395902436273/50000000000000) (2791804872873/100000000000000) (99922058241791/100000000000000) (49961029128743/50000000000000) (49922058241791/50000000000000) (24961029128743/25000000000000) (5581433339123/100000000000000) (697679167527/12500000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14639/524288) = (14639/262144) by norm_num] at h6
  have h7 := trig_dbl (14639/262144) (49922058241791/50000000000000) (24961029128743/25000000000000) (5581433339123/100000000000000) (697679167527/12500000000000) (9968847596387/10000000000000) (49844238013277/50000000000000) (4968847596387/5000000000000) (24844238013277/25000000000000) (5572732804567/50000000000000) (5572732807411/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14639/262144) = (14639/131072) by norm_num] at h7
  have h8 := trig_dbl (14639/131072) (4968847596387/5000000000000) (24844238013277/25000000000000) (5572732804567/50000000000000) (5572732807411/50000000000000) (98757785744483/100000000000000) (49378892996829/50000000000000) (48757785744483/50000000000000) (24378892996829/25000000000000) (22152048001023/100000000000000) (886081921611/4000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14639/131072) = (14639/65536) by norm_num] at h8
  have h9 := trig_dbl (14639/65536) (48757785744483/50000000000000) (24378892996829/25000000000000) (22152048001023/100000000000000) (886081921611/4000000000000) (23773216707049/25000000000000) (19018573560027/20000000000000) (11273216707049/12500000000000) (9018573560027/10000000000000) (8640678481883/20000000000000) (43203392706759/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14639/65536) = (14639/32768) by norm_num] at h9
  have h10 := trig_dbl (14639/32768) (11273216707049/12500000000000) (9018573560027/10000000000000) (8640678481883/20000000000000) (43203392706759/100000000000000) (10166833193927/12500000000000) (81334669057619/100000000000000) (3916833193927/6250000000000) (31334669057619/50000000000000) (77926592817761/100000000000000) (77926595033729/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14639/32768) = (14639/16384) by norm_num] at h10
  have h11 := trig_dbl (14639/16384) (3916833193927/6250000000000) (31334669057619/50000000000000) (77926592817761/100000000000000) (77926595033729/100000000000000) (39274450608763/100000000000000) (39274459398021/100000000000000) (-10725549391237/50000000000000) (-10725540601979/50000000000000) (24418037235059/25000000000000) (2441804066169/2500000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14639/16384) = (14639/8192) by norm_num] at h11
  have h12 := trig_dbl (14639/8192) (-10725549391237/50000000000000) (-10725540601979/50000000000000) (24418037235059/25000000000000) (2441804066169/2500000000000) (1150372212047/25000000000000) (920299277951/20000000000000) (-11349627787953/12500000000000) (-9079700722049/10000000000000) (-41903504184671/100000000000000) (-41903463965641/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14639/8192) = (14639/4096) by norm_num] at h12
  exact h12

theorem cs_63 : ((1273144646777/1562500000000) ≤ Real.cos (23203/4096) ∧ Real.cos (23203/4096) ≤ (40740641288299/50000000000000)) ∧ ((-11594490596603/20000000000000) ≤ Real.sin (23203/4096) ∧ Real.sin (23203/4096) ≤ (-28986202546989/50000000000000)) := by
  have h0 := trig_base (23203/33554432) (99999976091159/100000000000000) (49999988045581/50000000000000) (69150323123/100000000000000) (69150323127/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (23203/33554432) (99999976091159/100000000000000) (49999988045581/50000000000000) (69150323123/100000000000000) (69150323127/100000000000000) (99999952182323/100000000000000) (9999995218233/10000000000000) (49999952182323/50000000000000) (4999995218233/5000000000000) (138300613179/100000000000000) (34575153297/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23203/33554432) = (23203/16777216) by norm_num] at h1
  have h2 := trig_dbl (23203/16777216) (49999952182323/50000000000000) (4999995218233/5000000000000) (138300613179/100000000000000) (34575153297/25000000000000) (99999808729383/100000000000000) (24999952182353/25000000000000) (49999808729383/50000000000000) (12499952182353/12500000000000) (276600961829/100000000000000) (34575120231/12500000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23203/16777216) = (23203/8388608) by norm_num] at h2
  have h3 := trig_dbl (23203/8388608) (49999808729383/50000000000000) (12499952182353/12500000000000) (276600961829/100000000000000) (34575120231/12500000000000) (19999846983799/20000000000000) (12499904364889/12500000000000) (9999846983799/10000000000000) (6249904364889/6250000000000) (69149975929/12500000000000) (553199807471/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23203/8388608) = (23203/4194304) by norm_num] at h3
  have h4 := trig_dbl (23203/4194304) (9999846983799/10000000000000) (6249904364889/6250000000000) (69149975929/12500000000000) (553199807471/100000000000000) (99996939699393/100000000000000) (49998469849931/50000000000000) (49996939699393/50000000000000) (24998469849931/25000000000000) (1106382685157/100000000000000) (1106382685239/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23203/4194304) = (23203/2097152) by norm_num] at h4
  have h5 := trig_dbl (23203/2097152) (49996939699393/50000000000000) (24998469849931/25000000000000) (1106382685157/100000000000000) (1106382685239/100000000000000) (99987759172189/100000000000000) (49993879587033/50000000000000) (49987759172189/50000000000000) (24993879587033/25000000000000) (2212629935769/100000000000000) (442525987191/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23203/2097152) = (23203/1048576) by norm_num] at h5
  have h6 := trig_dbl (23203/1048576) (49987759172189/50000000000000) (24993879587033/25000000000000) (2212629935769/100000000000000) (442525987191/20000000000000) (9995104268227/10000000000000) (99951042689777/100000000000000) (4995104268227/5000000000000) (49951042689777/50000000000000) (884835298931/20000000000000) (2212088247597/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23203/1048576) = (23203/524288) by norm_num] at h6
  have h7 := trig_dbl (23203/524288) (4995104268227/5000000000000) (49951042689777/50000000000000) (884835298931/20000000000000) (2212088247597/50000000000000) (49902133300919/50000000000000) (99804266631837/100000000000000) (24902133300919/25000000000000) (49804266631837/50000000000000) (69060071537/781250000000) (4419844579571/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23203/524288) = (23203/262144) by norm_num] at h7
  have h8 := trig_dbl (23203/262144) (24902133300919/25000000000000) (49804266631837/50000000000000) (69060071537/781250000000) (4419844579571/50000000000000) (49609299434939/50000000000000) (19843719797881/20000000000000) (24609299434939/25000000000000) (9843719797881/10000000000000) (8805084708789/50000000000000) (17610169432979/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23203/262144) = (23203/131072) by norm_num] at h8
  have h9 := trig_dbl (23203/131072) (24609299434939/25000000000000) (9843719797881/10000000000000) (8805084708789/50000000000000) (17610169432979/100000000000000) (48449409494279/50000000000000) (19379763891839/20000000000000) (23449409494279/25000000000000) (9379763891839/10000000000000) (17334957291887/50000000000000) (34669914698291/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23203/131072) = (23203/65536) by norm_num] at h9
  have h10 := trig_dbl (23203/65536) (23449409494279/25000000000000) (9379763891839/10000000000000) (17334957291887/50000000000000) (34669914698291/100000000000000) (87979968900861/100000000000000) (87979970666647/100000000000000) (37979968900861/50000000000000) (37979970666647/50000000000000) (65039121936527/100000000000000) (32519561402017/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23203/65536) = (23203/32768) by norm_num] at h10
  have h11 := trig_dbl (23203/32768) (37979968900861/50000000000000) (37979970666647/50000000000000) (65039121936527/100000000000000) (32519561402017/50000000000000) (28849560754207/50000000000000) (2307965074943/4000000000000) (3849560754207/25000000000000) (307965074943/2000000000000) (12350919142443/12500000000000) (98807359051267/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23203/32768) = (23203/16384) by norm_num] at h11
  have h12 := trig_dbl (23203/16384) (3849560754207/25000000000000) (307965074943/2000000000000) (12350919142443/12500000000000) (98807359051267/100000000000000) (592764720013/25000000000000) (2371062184617/100000000000000) (-11907235279987/12500000000000) (-47628937815383/50000000000000) (7607298177461/25000000000000) (3803651966893/12500000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23203/16384) = (23203/8192) by norm_num] at h12
  have h13 := trig_dbl (23203/8192) (-11907235279987/12500000000000) (-47628937815383/50000000000000) (7607298177461/25000000000000) (3803651966893/12500000000000) (2835644646777/3125000000000) (90740641288299/100000000000000) (1273144646777/1562500000000) (40740641288299/50000000000000) (-11594490596603/20000000000000) (-28986202546989/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23203/8192) = (23203/4096) by norm_num] at h13
  exact h13

theorem cs_64 : ((-4666249269003/5000000000000) ≤ Real.cos (14373/4096) ∧ Real.cos (14373/4096) ≤ (-46662486105369/50000000000000)) ∧ ((-8980707459103/25000000000000) ≤ Real.sin (14373/4096) ∧ Real.sin (14373/4096) ≤ (-17961394709959/50000000000000)) := by
  have h0 := trig_base (14373/16777216) (99999963303461/100000000000000) (24999990825867/25000000000000) (85669745453/100000000000000) (4283487273/5000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (14373/16777216) (99999963303461/100000000000000) (24999990825867/25000000000000) (85669745453/100000000000000) (4283487273/5000000000000) (19999985321387/20000000000000) (1999998532139/2000000000000) (9999985321387/10000000000000) (999998532139/1000000000000) (17133942803/10000000000000) (34267885609/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/16777216) = (14373/8388608) by norm_num] at h1
  have h2 := trig_dbl (14373/8388608) (9999985321387/10000000000000) (999998532139/1000000000000) (17133942803/10000000000000) (34267885609/20000000000000) (19999941285591/20000000000000) (6249981651751/6250000000000) (9999941285591/10000000000000) (3124981651751/3125000000000) (171339176527/50000000000000) (171339176543/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/8388608) = (14373/4194304) by norm_num] at h2
  have h3 := trig_dbl (14373/4194304) (9999941285591/10000000000000) (3124981651751/3125000000000) (171339176527/50000000000000) (171339176543/50000000000000) (99998825715267/100000000000000) (12499853214439/12500000000000) (49998825715267/50000000000000) (6249853214439/6250000000000) (171338170519/25000000000000) (342676341071/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/4194304) = (14373/2097152) by norm_num] at h3
  have h4 := trig_dbl (14373/2097152) (49998825715267/50000000000000) (6249853214439/6250000000000) (171338170519/25000000000000) (342676341071/50000000000000) (3999812116649/4000000000000) (49997651458603/50000000000000) (1999812116649/2000000000000) (24997651458603/25000000000000) (171334146523/12500000000000) (342668293081/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/2097152) = (14373/1048576) by norm_num] at h4
  have h5 := trig_dbl (14373/1048576) (1999812116649/2000000000000) (24997651458603/25000000000000) (171334146523/12500000000000) (342668293081/25000000000000) (99981212547403/100000000000000) (3124412892229/3125000000000) (49981212547403/50000000000000) (1561912892229/1562500000000) (2741088817699/100000000000000) (1370544409017/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/1048576) = (14373/524288) by norm_num] at h5
  have h6 := trig_dbl (14373/524288) (49981212547403/50000000000000) (1561912892229/1562500000000) (2741088817699/100000000000000) (1370544409017/50000000000000) (99924864308347/100000000000000) (49962432162021/50000000000000) (49924864308347/50000000000000) (24962432162021/25000000000000) (1370029428087/25000000000000) (109602354269/2000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/524288) = (14373/262144) by norm_num] at h6
  have h7 := trig_dbl (14373/262144) (49924864308347/50000000000000) (24962432162021/25000000000000) (1370029428087/25000000000000) (109602354269/2000000000000) (49849841524137/50000000000000) (99699683110961/100000000000000) (24849841524137/25000000000000) (49699683110961/50000000000000) (10943765327309/100000000000000) (10943765332951/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/262144) = (14373/131072) by norm_num] at h7
  have h8 := trig_dbl (14373/131072) (24849841524137/25000000000000) (49699683110961/50000000000000) (10943765327309/100000000000000) (10943765332951/100000000000000) (19760467960791/20000000000000) (49401170026599/50000000000000) (9760467960791/10000000000000) (24401170026599/25000000000000) (21756066724877/100000000000000) (1359754172721/6250000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/131072) = (14373/65536) by norm_num] at h8
  have h9 := trig_dbl (14373/65536) (9760467960791/10000000000000) (24401170026599/25000000000000) (21756066724877/100000000000000) (1359754172721/6250000000000) (95266734813627/100000000000000) (95266735786719/100000000000000) (45266734813627/50000000000000) (45266735786719/50000000000000) (21234939222099/50000000000000) (42469878736567/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/65536) = (14373/32768) by norm_num] at h9
  have h10 := trig_dbl (14373/32768) (45266734813627/50000000000000) (45266735786719/50000000000000) (21234939222099/50000000000000) (42469878736567/100000000000000) (81963091227489/100000000000000) (40981547375693/50000000000000) (31963091227489/50000000000000) (15981547375693/25000000000000) (76898909004019/100000000000000) (76898911186487/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/32768) = (14373/16384) by norm_num] at h10
  have h11 := trig_dbl (14373/16384) (31963091227489/50000000000000) (15981547375693/25000000000000) (76898909004019/100000000000000) (76898911186487/100000000000000) (40865568032671/100000000000000) (10216394260861/25000000000000) (-9134431967329/50000000000000) (-2283605739139/12500000000000) (98317073751593/100000000000000) (19663417476257/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/16384) = (14373/8192) by norm_num] at h11
  have h12 := trig_dbl (14373/8192) (-9134431967329/50000000000000) (-2283605739139/12500000000000) (98317073751593/100000000000000) (19663417476257/20000000000000) (333750730997/10000000000000) (3337513894631/100000000000000) (-4666249269003/5000000000000) (-46662486105369/50000000000000) (-8980707459103/25000000000000) (-17961394709959/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/8192) = (14373/4096) by norm_num] at h12
  exact h12

theorem cs_65 : ((18771751435187/25000000000000) ≤ Real.cos (22781/4096) ∧ Real.cos (22781/4096) ≤ (146654365159/195312500000)) ∧ ((-13209000727311/20000000000000) ≤ Real.sin (22781/4096) ∧ Real.sin (22781/4096) ≤ (-66044954135361/100000000000000)) := by
  have h0 := trig_base (22781/33554432) (3999999078117/4000000000000) (3124999279779/3125000000000) (33946332707/50000000000000) (67892665417/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (22781/33554432) (3999999078117/4000000000000) (3124999279779/3125000000000) (33946332707/50000000000000) (67892665417/100000000000000) (19999990781171/20000000000000) (49999976952931/50000000000000) (9999990781171/10000000000000) (24999976952931/25000000000000) (135785299533/100000000000000) (6789264977/5000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/33554432) = (22781/16777216) by norm_num] at h1
  have h2 := trig_dbl (22781/16777216) (9999990781171/10000000000000) (24999976952931/25000000000000) (135785299533/100000000000000) (6789264977/5000000000000) (6249988476469/6250000000000) (99999815623533/100000000000000) (3124988476469/3125000000000) (49999815623533/50000000000000) (271570348709/100000000000000) (67892587181/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/16777216) = (22781/8388608) by norm_num] at h2
  have h3 := trig_dbl (22781/8388608) (3124988476469/3125000000000) (49999815623533/50000000000000) (271570348709/100000000000000) (67892587181/25000000000000) (799994099963/800000000000) (24999815623873/25000000000000) (399994099963/400000000000) (12499815623873/12500000000000) (54313869457/10000000000000) (543138694601/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/8388608) = (22781/4194304) by norm_num] at h3
  have h4 := trig_dbl (22781/4194304) (399994099963/400000000000) (12499815623873/12500000000000) (54313869457/10000000000000) (543138694601/100000000000000) (12499631250407/12500000000000) (3999882000149/4000000000000) (6249631250407/6250000000000) (1999882000149/2000000000000) (67891335403/6250000000000) (1086261366513/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/4194304) = (22781/2097152) by norm_num] at h4
  have h5 := trig_dbl (22781/2097152) (6249631250407/6250000000000) (1999882000149/2000000000000) (67891335403/6250000000000) (1086261366513/100000000000000) (99988200361123/100000000000000) (99988200363/100000000000) (49988200361123/50000000000000) (49988200363/50000000000) (543098638549/25000000000000) (2172394554347/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/2097152) = (22781/1048576) by norm_num] at h5
  have h6 := trig_dbl (22781/1048576) (49988200361123/50000000000000) (49988200363/50000000000) (543098638549/25000000000000) (2172394554347/100000000000000) (99952807013751/100000000000000) (49976403510629/50000000000000) (49952807013751/50000000000000) (24976403510629/25000000000000) (2171881884771/50000000000000) (542970471251/12500000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/1048576) = (22781/524288) by norm_num] at h6
  have h7 := trig_dbl (22781/524288) (49952807013751/50000000000000) (24976403510629/25000000000000) (2171881884771/50000000000000) (542970471251/12500000000000) (49905658571061/50000000000000) (49905658586061/50000000000000) (24905658571061/25000000000000) (24905658586061/25000000000000) (867932773173/10000000000000) (4339663866983/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/524288) = (22781/262144) by norm_num] at h7
  have h8 := trig_dbl (22781/262144) (24905658571061/25000000000000) (24905658586061/25000000000000) (867932773173/10000000000000) (4339663866983/50000000000000) (49623346308661/50000000000000) (9924669273687/10000000000000) (24623346308661/25000000000000) (4924669273687/5000000000000) (270205466391/1562500000000) (2161643732987/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/262144) = (22781/131072) by norm_num] at h8
  have h9 := trig_dbl (22781/131072) (24623346308661/25000000000000) (4924669273687/5000000000000) (270205466391/1562500000000) (2161643732987/12500000000000) (97009469349799/100000000000000) (24252367455197/25000000000000) (47009469349799/50000000000000) (11752367455197/12500000000000) (17032608700003/50000000000000) (17032608755999/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/131072) = (22781/65536) by norm_num] at h9
  have h10 := trig_dbl (22781/65536) (47009469349799/50000000000000) (11752367455197/12500000000000) (17032608700003/50000000000000) (17032608755999/50000000000000) (88395608341987/100000000000000) (5524725632079/6250000000000) (38395608341987/50000000000000) (2399725632079/3125000000000) (8006938966299/12500000000000) (32027756291377/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/65536) = (22781/32768) by norm_num] at h10
  have h11 := trig_dbl (22781/32768) (38395608341987/50000000000000) (2399725632079/3125000000000) (8006938966299/12500000000000) (32027756291377/50000000000000) (1179378191961/2000000000000) (7371114379849/12500000000000) (179378191961/1000000000000) (1121114379849/6250000000000) (98378013621827/100000000000000) (24594504867327/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/32768) = (22781/16384) by norm_num] at h11
  have h12 := trig_dbl (22781/16384) (179378191961/1000000000000) (1121114379849/6250000000000) (98378013621827/100000000000000) (24594504867327/25000000000000) (3217653575119/100000000000000) (3217657478923/100000000000000) (-46782346424881/50000000000000) (-46782342521077/50000000000000) (7058748084879/20000000000000) (17646881966097/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/16384) = (22781/8192) by norm_num] at h12
  have h13 := trig_dbl (22781/8192) (-46782346424881/50000000000000) (-46782342521077/50000000000000) (7058748084879/20000000000000) (17646881966097/50000000000000) (43771751435187/50000000000000) (341966865159/390625000000) (18771751435187/25000000000000) (146654365159/195312500000) (-13209000727311/20000000000000) (-66044954135361/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/8192) = (22781/4096) by norm_num] at h13
  exact h13

theorem cs_66 : ((-42295989371089/50000000000000) ≤ Real.cos (3793/1024) ∧ Real.cos (3793/1024) ≤ (-4229597890201/5000000000000)) ∧ ((-13332763008633/25000000000000) ≤ Real.sin (3793/1024) ∧ Real.sin (3793/1024) ≤ (-2133240284633/4000000000000)) := by
  have h0 := trig_base (3793/4194304) (3124998722191/3125000000000) (2499998977753/2500000000000) (90432154723/100000000000000) (90432154731/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (3793/4194304) (3124998722191/3125000000000) (2499998977753/2500000000000) (90432154723/100000000000000) (90432154731/100000000000000) (1249998977753/1250000000000) (99999918220257/100000000000000) (624998977753/625000000000) (49999918220257/50000000000000) (18086423549/10000000000000) (180864235507/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3793/4194304) = (3793/2097152) by norm_num] at h1
  have h2 := trig_dbl (3793/2097152) (624998977753/625000000000) (49999918220257/50000000000000) (18086423549/10000000000000) (180864235507/100000000000000) (99999672881227/100000000000000) (6249979555081/6250000000000) (49999672881227/50000000000000) (3124979555081/3125000000000) (180863939669/50000000000000) (361727879373/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3793/2097152) = (3793/1048576) by norm_num] at h2
  have h3 := trig_dbl (3793/1048576) (49999672881227/50000000000000) (3124979555081/3125000000000) (180863939669/50000000000000) (361727879373/100000000000000) (24999672882297/25000000000000) (19999738305893/20000000000000) (12499672882297/12500000000000) (9999738305893/10000000000000) (180862756389/25000000000000) (180862756407/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3793/1048576) = (3793/524288) by norm_num] at h3
  have h4 := trig_dbl (3793/524288) (12499672882297/12500000000000) (9999738305893/10000000000000) (180862756389/25000000000000) (180862756407/25000000000000) (19998953237047/20000000000000) (12499345773293/12500000000000) (9998953237047/10000000000000) (6249345773293/6250000000000) (1446864186529/100000000000000) (723432093341/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3793/524288) = (3793/262144) by norm_num] at h4
  have h5 := trig_dbl (3793/262144) (9998953237047/10000000000000) (6249345773293/6250000000000) (1446864186529/100000000000000) (723432093341/50000000000000) (24994766459163/25000000000000) (99979065841089/100000000000000) (12494766459163/12500000000000) (49979065841089/50000000000000) (723356367073/25000000000000) (2893425468663/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3793/262144) = (3793/131072) by norm_num] at h5
  have h6 := trig_dbl (3793/131072) (12494766459163/12500000000000) (49979065841089/50000000000000) (723356367073/25000000000000) (2893425468663/100000000000000) (3996651235047/4000000000000) (99916280893917/100000000000000) (1996651235047/2000000000000) (49916280893917/50000000000000) (361526754933/6250000000000) (723053510023/12500000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3793/131072) = (3793/65536) by norm_num] at h6
  have h7 := trig_dbl (3793/65536) (1996651235047/2000000000000) (49916280893917/50000000000000) (361526754933/6250000000000) (723053510023/12500000000000) (99665403860367/100000000000000) (99665403931217/100000000000000) (49665403860367/50000000000000) (49665403931217/50000000000000) (1443685683479/12500000000000) (5774742737223/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3793/65536) = (3793/32768) by norm_num] at h7
  have h8 := trig_dbl (3793/32768) (49665403860367/50000000000000) (49665403931217/50000000000000) (1443685683479/12500000000000) (5774742737223/50000000000000) (49333046812267/50000000000000) (49333046953019/50000000000000) (24333046812267/25000000000000) (24333046953019/25000000000000) (5736098601393/25000000000000) (5736098612861/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3793/32768) = (3793/16384) by norm_num] at h8
  have h9 := trig_dbl (3793/16384) (24333046812267/25000000000000) (24333046953019/25000000000000) (5736098601393/25000000000000) (5736098612861/25000000000000) (23683886686719/25000000000000) (94735547842853/100000000000000) (11183886686719/12500000000000) (44735547842853/50000000000000) (5583070231499/12500000000000) (44664562199647/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3793/16384) = (3793/8192) by norm_num] at h9
  have h10 := trig_dbl (3793/8192) (11183886686719/12500000000000) (44735547842853/50000000000000) (5583070231499/12500000000000) (44664562199647/100000000000000) (80050765709677/100000000000000) (10006346204001/12500000000000) (30050765709677/50000000000000) (3756346204001/6250000000000) (3996187189317/5000000000000) (2497617073953/3125000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3793/8192) = (3793/4096) by norm_num] at h10
  have h11 := trig_dbl (3793/4096) (30050765709677/50000000000000) (3756346204001/6250000000000) (3996187189317/5000000000000) (2497617073953/3125000000000) (7224388157903/20000000000000) (36121950219041/100000000000000) (-2775611842097/10000000000000) (-13878049780959/50000000000000) (48035393983271/50000000000000) (19214160721493/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3793/4096) = (3793/2048) by norm_num] at h11
  have h12 := trig_dbl (3793/2048) (-2775611842097/10000000000000) (-13878049780959/50000000000000) (48035393983271/50000000000000) (19214160721493/20000000000000) (7704010628911/100000000000000) (770402109799/10000000000000) (-42295989371089/50000000000000) (-4229597890201/5000000000000) (-13332763008633/25000000000000) (-2133240284633/4000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3793/2048) = (3793/1024) by norm_num] at h12
  exact h12

theorem cs_67 : ((22902233856719/25000000000000) ≤ Real.cos (12023/2048) ∧ Real.cos (12023/2048) ≤ (2862779900341/3125000000000)) ∧ ((-20048710838911/50000000000000) ≤ Real.sin (12023/2048) ∧ Real.sin (12023/2048) ≤ (-40097364702311/100000000000000)) := by
  have h0 := trig_base (12023/16777216) (99999974322311/100000000000000) (19999994864463/20000000000000) (35831329139/50000000000000) (35831329141/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (12023/16777216) (99999974322311/100000000000000) (19999994864463/20000000000000) (35831329139/50000000000000) (35831329141/50000000000000) (24999987161157/25000000000000) (99999948644637/100000000000000) (12499987161157/12500000000000) (49999948644637/50000000000000) (143325279753/100000000000000) (71662639881/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12023/16777216) = (12023/8388608) by norm_num] at h1
  have h2 := trig_dbl (12023/8388608) (12499987161157/12500000000000) (49999948644637/50000000000000) (143325279753/100000000000000) (71662639881/50000000000000) (99999794578617/100000000000000) (49999897289327/50000000000000) (49999794578617/50000000000000) (24999897289327/25000000000000) (57330053017/20000000000000) (17915641569/6250000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12023/8388608) = (12023/4194304) by norm_num] at h2
  have h3 := trig_dbl (12023/4194304) (49999794578617/50000000000000) (24999897289327/25000000000000) (57330053017/20000000000000) (17915641569/6250000000000) (19999835663231/20000000000000) (6249948644769/6250000000000) (9999835663231/10000000000000) (3124948644769/3125000000000) (286649087403/50000000000000) (114659634969/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12023/4194304) = (12023/2097152) by norm_num] at h3
  have h4 := trig_dbl (12023/2097152) (9999835663231/10000000000000) (3124948644769/3125000000000) (286649087403/50000000000000) (114659634969/20000000000000) (49998356645813/50000000000000) (99996713292223/100000000000000) (24998356645813/25000000000000) (49996713292223/50000000000000) (573288753409/50000000000000) (11465775069/1000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12023/2097152) = (12023/1048576) by norm_num] at h4
  have h5 := trig_dbl (12023/1048576) (24998356645813/25000000000000) (49996713292223/50000000000000) (573288753409/50000000000000) (11465775069/1000000000000) (49993426799301/50000000000000) (9998685360099/10000000000000) (24993426799301/25000000000000) (4998685360099/5000000000000) (91720171/4000000000) (286625534399/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12023/1048576) = (12023/524288) by norm_num] at h5
  have h6 := trig_dbl (12023/524288) (24993426799301/25000000000000) (4998685360099/5000000000000) (91720171/4000000000) (286625534399/12500000000000) (49973710653761/50000000000000) (99947421317073/100000000000000) (24973710653761/25000000000000) (49947421317073/50000000000000) (916960551963/20000000000000) (4584802760419/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12023/524288) = (12023/262144) by norm_num] at h6
  have h7 := trig_dbl (12023/262144) (24973710653761/25000000000000) (49947421317073/50000000000000) (916960551963/20000000000000) (4584802760419/100000000000000) (24947448952711/25000000000000) (6236862240563/6250000000000) (12447448952711/12500000000000) (3111862240563/3125000000000) (4579981501127/50000000000000) (4579981502607/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12023/262144) = (12023/131072) by norm_num] at h7
  have h8 := trig_dbl (12023/131072) (12447448952711/12500000000000) (3111862240563/3125000000000) (4579981501127/50000000000000) (4579981502607/50000000000000) (99160950675421/100000000000000) (24790237706859/25000000000000) (49160950675421/50000000000000) (12290237706859/12500000000000) (4560726875171/25000000000000) (18242907520563/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12023/131072) = (12023/65536) by norm_num] at h8
  have h9 := trig_dbl (12023/65536) (49160950675421/50000000000000) (12290237706859/12500000000000) (4560726875171/25000000000000) (18242907520563/100000000000000) (96671962852447/100000000000000) (1510499428911/1562500000000) (46671962852447/50000000000000) (729249428911/781250000000) (7174709406539/20000000000000) (7174709436543/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12023/65536) = (12023/32768) by norm_num] at h9
  have h10 := trig_dbl (12023/32768) (46671962852447/50000000000000) (729249428911/781250000000) (7174709406539/20000000000000) (7174709436543/20000000000000) (87130884660007/100000000000000) (87130886892261/100000000000000) (37130884660007/50000000000000) (37130886892261/50000000000000) (33485777089909/50000000000000) (33485777658889/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12023/32768) = (12023/16384) by norm_num] at h10
  have h11 := trig_dbl (12023/16384) (37130884660007/50000000000000) (37130886892261/50000000000000) (33485777089909/50000000000000) (33485777658889/50000000000000) (55148103825389/100000000000000) (13787027614059/25000000000000) (5148103825389/50000000000000) (1287027614059/12500000000000) (99468522150089/100000000000000) (99468529820129/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12023/16384) = (12023/8192) by norm_num] at h11
  have h12 := trig_dbl (12023/8192) (5148103825389/50000000000000) (1287027614059/12500000000000) (99468522150089/100000000000000) (99468529820129/100000000000000) (1060118919879/100000000000000) (212024330157/20000000000000) (-48939881080121/50000000000000) (-9787975669843/10000000000000) (10241485587733/50000000000000) (10241499568669/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12023/8192) = (12023/4096) by norm_num] at h12
  have h13 := trig_dbl (12023/4096) (-48939881080121/50000000000000) (-9787975669843/10000000000000) (10241485587733/50000000000000) (10241499568669/50000000000000) (47902233856719/50000000000000) (5987779900341/6250000000000) (22902233856719/25000000000000) (2862779900341/3125000000000) (-20048710838911/50000000000000) (-40097364702311/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12023/4096) = (12023/2048) by norm_num] at h13
  exact h13

theorem cs_68 : ((-7697214454417/10000000000000) ≤ Real.cos (1963/512) ∧ Real.cos (1963/512) ≤ (-38486058770941/50000000000000)) ∧ ((-63838028829293/100000000000000) ≤ Real.sin (1963/512) ∧ Real.sin (1963/512) ≤ (-63837979481353/100000000000000)) := by
  have h0 := trig_base (1963/2097152) (49999978096131/50000000000000) (99999956192271/100000000000000) (46801560241/50000000000000) (93603120491/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1963/2097152) (49999978096131/50000000000000) (99999956192271/100000000000000) (46801560241/50000000000000) (93603120491/100000000000000) (99999912384543/100000000000000) (49999956192281/50000000000000) (49999912384543/50000000000000) (24999956192281/25000000000000) (187206158953/100000000000000) (46801539743/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1963/2097152) = (1963/1048576) by norm_num] at h1
  have h2 := trig_dbl (1963/1048576) (49999912384543/50000000000000) (24999956192281/25000000000000) (187206158953/100000000000000) (46801539743/25000000000000) (99999649538479/100000000000000) (24999912384639/25000000000000) (49999649538479/50000000000000) (12499912384639/12500000000000) (374411661819/100000000000000) (374411661859/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1963/1048576) = (1963/524288) by norm_num] at h2
  have h3 := trig_dbl (1963/524288) (49999649538479/50000000000000) (12499912384639/12500000000000) (374411661819/100000000000000) (374411661859/100000000000000) (24999649539707/25000000000000) (99998598159137/100000000000000) (12499649539707/12500000000000) (49998598159137/50000000000000) (374409037481/50000000000000) (187204518761/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1963/524288) = (1963/262144) by norm_num] at h3
  have h4 := trig_dbl (1963/262144) (12499649539707/12500000000000) (49998598159137/50000000000000) (374409037481/50000000000000) (187204518761/25000000000000) (49997196356959/50000000000000) (19998878543031/20000000000000) (24997196356959/25000000000000) (9998878543031/10000000000000) (1497594160963/100000000000000) (1497594161137/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1963/262144) = (1963/131072) by norm_num] at h4
  have h5 := trig_dbl (1963/131072) (24997196356959/25000000000000) (9998878543031/10000000000000) (1497594160963/100000000000000) (1497594161137/100000000000000) (49988786056669/50000000000000) (49988786059143/50000000000000) (24988786056669/25000000000000) (24988786059143/25000000000000) (299485242437/10000000000000) (2994852424793/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1963/131072) = (1963/65536) by norm_num] at h5
  have h6 := trig_dbl (1963/65536) (24988786056669/25000000000000) (24988786059143/25000000000000) (299485242437/10000000000000) (2994852424793/100000000000000) (24977577143439/25000000000000) (4995515429677/5000000000000) (12477577143439/12500000000000) (2495515429677/2500000000000) (598701812031/10000000000000) (5987018121749/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1963/65536) = (1963/32768) by norm_num] at h6
  have h7 := trig_dbl (1963/32768) (12477577143439/12500000000000) (2495515429677/2500000000000) (598701812031/10000000000000) (5987018121749/100000000000000) (99641556077101/100000000000000) (1556899314939/1562500000000) (49641556077101/50000000000000) (775649314939/781250000000) (11952556872853/100000000000000) (2390511376093/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1963/32768) = (1963/16384) by norm_num] at h7
  have h8 := trig_dbl (1963/16384) (49641556077101/50000000000000) (775649314939/781250000000) (11952556872853/100000000000000) (2390511376093/20000000000000) (49285681795119/50000000000000) (49285681951977/50000000000000) (24285681795119/25000000000000) (24285681951977/25000000000000) (11866870445369/50000000000000) (11866870471811/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1963/16384) = (1963/8192) by norm_num] at h8
  have h9 := trig_dbl (1963/8192) (24285681795119/25000000000000) (24285681951977/25000000000000) (11866870445369/50000000000000) (11866870471811/50000000000000) (94367094440603/100000000000000) (47183547829807/50000000000000) (44367094440603/50000000000000) (22183547829807/25000000000000) (46111206326421/100000000000000) (23055603363497/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1963/8192) = (1963/4096) by norm_num] at h9
  have h10 := trig_dbl (1963/4096) (44367094440603/50000000000000) (22183547829807/25000000000000) (46111206326421/100000000000000) (23055603363497/50000000000000) (15747512552811/20000000000000) (39368783545387/50000000000000) (5747512552811/10000000000000) (14368783545387/25000000000000) (40916404917089/50000000000000) (639318849949/781250000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1963/4096) = (1963/2048) by norm_num] at h10
  have h11 := trig_dbl (1963/2048) (5747512552811/10000000000000) (14368783545387/25000000000000) (40916404917089/50000000000000) (639318849949/781250000000) (412923756809/1250000000000) (3303391049187/10000000000000) (-212076243191/625000000000) (-1696608950813/5000000000000) (47033510175373/50000000000000) (94067037915167/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1963/2048) = (1963/1024) by norm_num] at h11
  have h12 := trig_dbl (1963/1024) (-212076243191/625000000000) (-1696608950813/5000000000000) (47033510175373/50000000000000) (94067037915167/100000000000000) (2302785545583/20000000000000) (11513941229059/100000000000000) (-7697214454417/10000000000000) (-38486058770941/50000000000000) (-63838028829293/100000000000000) (-63837979481353/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1963/1024) = (1963/512) by norm_num] at h12
  exact h12

theorem cs_69 : ((12234366913899/12500000000000) ≤ Real.cos (12445/2048) ∧ Real.cos (12445/2048) ≤ (48937472940053/50000000000000)) ∧ ((-5126506335289/25000000000000) ≤ Real.sin (12445/2048) ∧ Real.sin (12445/2048) ≤ (-2050597206003/10000000000000)) := by
  have h0 := trig_base (12445/16777216) (49999986244067/50000000000000) (49999986244069/50000000000000) (37088986809/50000000000000) (37088986811/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (12445/16777216) (49999986244067/50000000000000) (49999986244069/50000000000000) (37088986809/50000000000000) (37088986811/50000000000000) (3999997799051/4000000000000) (24999986244071/25000000000000) (1999997799051/2000000000000) (12499986244071/12500000000000) (7417795321/5000000000000) (148355906429/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12445/16777216) = (12445/8388608) by norm_num] at h1
  have h2 := trig_dbl (12445/8388608) (1999997799051/2000000000000) (12499986244071/12500000000000) (7417795321/5000000000000) (148355906429/100000000000000) (99999779905221/100000000000000) (49999889952629/50000000000000) (49999779905221/50000000000000) (24999889952629/25000000000000) (74177871579/25000000000000) (59342297267/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12445/8388608) = (12445/4194304) by norm_num] at h2
  have h3 := trig_dbl (12445/4194304) (49999779905221/50000000000000) (24999889952629/25000000000000) (74177871579/25000000000000) (59342297267/20000000000000) (99999119622821/100000000000000) (9999911962297/10000000000000) (49999119622821/50000000000000) (4999911962297/5000000000000) (296710180223/50000000000000) (118684072097/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12445/4194304) = (12445/2097152) by norm_num] at h3
  have h4 := trig_dbl (12445/2097152) (49999119622821/50000000000000) (4999911962297/5000000000000) (296710180223/50000000000000) (118684072097/20000000000000) (49998239261143/50000000000000) (99996478522883/100000000000000) (24998239261143/25000000000000) (49996478522883/50000000000000) (593409911771/50000000000000) (148352477953/12500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12445/2097152) = (12445/1048576) by norm_num] at h4
  have h5 := trig_dbl (12445/1048576) (24998239261143/25000000000000) (49996478522883/50000000000000) (593409911771/50000000000000) (148352477953/12500000000000) (12498239323147/12500000000000) (19997182917513/20000000000000) (6248239323147/6250000000000) (9997182917513/10000000000000) (2373472472701/100000000000000) (1186736236447/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12445/1048576) = (12445/524288) by norm_num] at h5
  have h6 := trig_dbl (12445/524288) (6248239323147/6250000000000) (9997182917513/10000000000000) (2373472472701/100000000000000) (1186736236447/50000000000000) (4997183313833/5000000000000) (49971833143107/50000000000000) (2497183313833/2500000000000) (24971833143107/25000000000000) (4745607691627/100000000000000) (4745607692241/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12445/524288) = (12445/262144) by norm_num] at h6
  have h7 := trig_dbl (12445/262144) (2497183313833/2500000000000) (24971833143107/25000000000000) (4745607691627/100000000000000) (4745607692241/100000000000000) (3990991681847/4000000000000) (99774792084349/100000000000000) (1990991681847/2000000000000) (49774792084349/50000000000000) (4740260936611/50000000000000) (9480521876263/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12445/262144) = (12445/131072) by norm_num] at h7
  have h8 := trig_dbl (12445/131072) (1990991681847/2000000000000) (49774792084349/50000000000000) (4740260936611/50000000000000) (9480521876263/100000000000000) (49550598464799/50000000000000) (99101197081607/100000000000000) (24550598464799/25000000000000) (49101197081607/50000000000000) (18875640189153/100000000000000) (3775128041937/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12445/131072) = (12445/65536) by norm_num] at h8
  have h9 := trig_dbl (12445/65536) (24550598464799/25000000000000) (49101197081607/50000000000000) (18875640189153/100000000000000) (3775128041937/20000000000000) (48218550798383/50000000000000) (96437102193873/100000000000000) (23218550798383/25000000000000) (46437102193873/50000000000000) (37072661043993/100000000000000) (3707266119909/10000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12445/65536) = (12445/32768) by norm_num] at h9
  have h10 := trig_dbl (12445/32768) (23218550798383/25000000000000) (46437102193873/50000000000000) (37072661043993/100000000000000) (3707266119909/10000000000000) (43128088094167/50000000000000) (86256178406569/100000000000000) (18128088094167/25000000000000) (36256178406569/50000000000000) (34430938547247/50000000000000) (68861878268039/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12445/32768) = (12445/16384) by norm_num] at h10
  have h11 := trig_dbl (12445/16384) (18128088094167/25000000000000) (36256178406569/50000000000000) (34430938547247/50000000000000) (68861878268039/100000000000000) (2629020623599/5000000000000) (52580418905959/100000000000000) (129020623599/2500000000000) (2580418905959/50000000000000) (19973346788779/20000000000000) (99866741755899/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12445/16384) = (12445/8192) by norm_num] at h11
  have h12 := trig_dbl (12445/8192) (129020623599/2500000000000) (2580418905959/50000000000000) (19973346788779/20000000000000) (99866741755899/100000000000000) (266341141021/100000000000000) (26634246921/10000000000000) (-49733658858979/50000000000000) (-4973365753079/5000000000000) (10307894632189/100000000000000) (5153960570069/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12445/8192) = (12445/4096) by norm_num] at h12
  have h13 := trig_dbl (12445/4096) (-49733658858979/50000000000000) (-4973365753079/5000000000000) (10307894632189/100000000000000) (5153960570069/50000000000000) (24734366913899/25000000000000) (98937472940053/100000000000000) (12234366913899/12500000000000) (48937472940053/50000000000000) (-5126506335289/25000000000000) (-2050597206003/10000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12445/4096) = (12445/2048) by norm_num] at h13
  exact h13

theorem cs_70 : ((-4047635227457/5000000000000) ≤ Real.cos (7719/2048) ∧ Real.cos (7719/2048) ≤ (-2023817047569/2500000000000)) ∧ ((-58708294333301/100000000000000) ≤ Real.sin (7719/2048) ∧ Real.sin (7719/2048) ≤ (-58708249744021/100000000000000)) := by
  have h0 := trig_base (7719/8388608) (24999989415939/25000000000000) (24999989415941/25000000000000) (46008818807/50000000000000) (92017637623/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (7719/8388608) (24999989415939/25000000000000) (24999989415941/25000000000000) (46008818807/50000000000000) (92017637623/100000000000000) (99999915327529/100000000000000) (49999957663773/50000000000000) (49999915327529/50000000000000) (24999957663773/25000000000000) (92017598657/50000000000000) (184035197333/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/8388608) = (7719/4194304) by norm_num] at h1
  have h2 := trig_dbl (7719/4194304) (49999915327529/50000000000000) (24999957663773/25000000000000) (92017598657/50000000000000) (184035197333/100000000000000) (49999830655201/50000000000000) (99999661310471/100000000000000) (24999830655201/25000000000000) (49999661310471/50000000000000) (368069771319/100000000000000) (184034885679/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/4194304) = (7719/2097152) by norm_num] at h2
  have h3 := trig_dbl (7719/2097152) (24999830655201/25000000000000) (49999661310471/50000000000000) (368069771319/100000000000000) (184034885679/50000000000000) (24999661311549/25000000000000) (99998645246473/100000000000000) (12499661311549/12500000000000) (49998645246473/50000000000000) (736134556181/100000000000000) (736134556261/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/2097152) = (7719/1048576) by norm_num] at h3
  have h4 := trig_dbl (7719/1048576) (12499661311549/12500000000000) (49998645246473/50000000000000) (736134556181/100000000000000) (736134556261/100000000000000) (49997290529099/50000000000000) (99994581059307/100000000000000) (24997290529099/25000000000000) (49994581059307/50000000000000) (736114610559/50000000000000) (1472229221287/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/1048576) = (7719/524288) by norm_num] at h4
  have h5 := trig_dbl (7719/524288) (24997290529099/25000000000000) (49994581059307/50000000000000) (736114610559/50000000000000) (1472229221287/100000000000000) (99978325407389/100000000000000) (3999133016473/4000000000000) (49978325407389/50000000000000) (1999133016473/2000000000000) (2944139325257/100000000000000) (2944139325661/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/524288) = (7719/262144) by norm_num] at h5
  have h6 := trig_dbl (7719/262144) (49978325407389/50000000000000) (1999133016473/2000000000000) (2944139325257/100000000000000) (2944139325661/100000000000000) (49956660210537/50000000000000) (99913320438811/100000000000000) (24956660210537/25000000000000) (49913320438811/50000000000000) (1177145225939/20000000000000) (2942863065513/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/262144) = (7719/131072) by norm_num] at h6
  have h7 := trig_dbl (7719/131072) (24956660210537/25000000000000) (49913320438811/50000000000000) (1177145225939/20000000000000) (2942863065513/50000000000000) (3114174444321/3125000000000) (49826791144549/50000000000000) (1551674444321/1562500000000) (24826791144549/25000000000000) (5875522684443/50000000000000) (293776134393/2500000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/131072) = (7719/65536) by norm_num] at h7
  have h8 := trig_dbl (7719/65536) (1551674444321/1562500000000) (24826791144549/25000000000000) (5875522684443/50000000000000) (293776134393/2500000000000) (98619129084267/100000000000000) (9861912936561/10000000000000) (48619129084267/50000000000000) (4861912936561/5000000000000) (4667851978997/20000000000000) (466785198837/2000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/65536) = (7719/32768) by norm_num] at h8
  have h9 := trig_dbl (7719/32768) (48619129084267/50000000000000) (4861912936561/5000000000000) (4667851978997/20000000000000) (466785198837/2000000000000) (11819098564563/12500000000000) (94552789610797/100000000000000) (5569098564563/6250000000000) (44552789610797/50000000000000) (45389379582621/100000000000000) (45389379936417/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/32768) = (7719/16384) by norm_num] at h9
  have h10 := trig_dbl (7719/16384) (5569098564563/6250000000000) (44552789610797/50000000000000) (45389379582621/100000000000000) (45389379936417/100000000000000) (79398038583853/100000000000000) (39699021242079/50000000000000) (29398038583853/50000000000000) (14699021242079/25000000000000) (80888937177593/100000000000000) (80888939794869/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/16384) = (7719/8192) by norm_num] at h10
  have h11 := trig_dbl (7719/8192) (29398038583853/50000000000000) (14699021242079/25000000000000) (80888937177593/100000000000000) (80888939794869/100000000000000) (8642446725777/25000000000000) (6913959215203/20000000000000) (-3857553274223/12500000000000) (-3086040784797/10000000000000) (95119043846149/100000000000000) (95119059543523/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/8192) = (7719/4096) by norm_num] at h11
  have h12 := trig_dbl (7719/4096) (-3857553274223/12500000000000) (-3086040784797/10000000000000) (95119043846149/100000000000000) (95119059543523/100000000000000) (952364772543/10000000000000) (476182952431/5000000000000) (-4047635227457/5000000000000) (-2023817047569/2500000000000) (-58708294333301/100000000000000) (-58708249744021/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/4096) = (7719/2048) by norm_num] at h12
  exact h12

theorem cs_71 : ((9524699377073/10000000000000) ≤ Real.cos (6117/1024) ∧ Real.cos (6117/1024) ≤ (23811752435539/25000000000000)) ∧ ((-30463261592267/100000000000000) ≤ Real.sin (6117/1024) ∧ Real.sin (6117/1024) ≤ (-30463206487977/100000000000000)) := by
  have h0 := trig_base (6117/8388608) (99999973413131/100000000000000) (19999994682627/20000000000000) (36460157977/50000000000000) (36460157979/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (6117/8388608) (99999973413131/100000000000000) (19999994682627/20000000000000) (36460157977/50000000000000) (36460157979/50000000000000) (99999946826269/100000000000000) (49999973413139/50000000000000) (49999946826269/50000000000000) (24999973413139/25000000000000) (145840593133/100000000000000) (72920296571/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/8388608) = (6117/4194304) by norm_num] at h1
  have h2 := trig_dbl (6117/4194304) (49999946826269/50000000000000) (24999973413139/25000000000000) (145840593133/100000000000000) (72920296571/50000000000000) (99999787305189/100000000000000) (49999893652613/50000000000000) (49999787305189/50000000000000) (24999893652613/25000000000000) (29168087607/10000000000000) (291680876089/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/4194304) = (6117/2097152) by norm_num] at h2
  have h3 := trig_dbl (6117/2097152) (49999787305189/50000000000000) (24999893652613/25000000000000) (29168087607/10000000000000) (291680876089/100000000000000) (19999829844513/20000000000000) (49999574611357/50000000000000) (9999829844513/10000000000000) (24999574611357/25000000000000) (583359270579/100000000000000) (583359270619/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/2097152) = (6117/1048576) by norm_num] at h3
  have h4 := trig_dbl (6117/1048576) (9999829844513/10000000000000) (24999574611357/25000000000000) (583359270579/100000000000000) (583359270619/100000000000000) (24999149229803/25000000000000) (99996596919809/100000000000000) (12499149229803/12500000000000) (49996596919809/50000000000000) (1166698688801/100000000000000) (583349344443/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/1048576) = (6117/524288) by norm_num] at h4
  have h5 := trig_dbl (6117/524288) (12499149229803/12500000000000) (49996596919809/50000000000000) (1166698688801/100000000000000) (583349344443/50000000000000) (49993194070043/50000000000000) (3999455525699/4000000000000) (24993194070043/25000000000000) (1999455525699/2000000000000) (1166619281403/50000000000000) (466647712601/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/524288) = (6117/262144) by norm_num] at h5
  have h6 := trig_dbl (6117/262144) (24993194070043/25000000000000) (1999455525699/2000000000000) (1166619281403/50000000000000) (466647712601/20000000000000) (99945559971653/100000000000000) (99945559981207/100000000000000) (49945559971653/50000000000000) (49945559981207/50000000000000) (4665206736953/100000000000000) (186608269503/4000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/262144) = (6117/131072) by norm_num] at h6
  have h7 := trig_dbl (6117/131072) (49945559971653/50000000000000) (49945559981207/50000000000000) (4665206736953/100000000000000) (186608269503/4000000000000) (99782358435279/100000000000000) (49891179236727/50000000000000) (49782358435279/50000000000000) (24891179236727/25000000000000) (372810180577/4000000000000) (2330063629363/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/131072) = (6117/65536) by norm_num] at h7
  have h8 := trig_dbl (6117/65536) (49782358435279/50000000000000) (24891179236727/25000000000000) (372810180577/4000000000000) (2330063629363/25000000000000) (99131328455143/100000000000000) (4956566430359/5000000000000) (49131328455143/50000000000000) (2456566430359/2500000000000) (3711874007561/20000000000000) (3711874011613/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/65536) = (6117/32768) by norm_num] at h8
  have h9 := trig_dbl (6117/32768) (49131328455143/50000000000000) (2456566430359/2500000000000) (3711874007561/20000000000000) (3711874011613/20000000000000) (19311099486137/20000000000000) (96555498028269/100000000000000) (9311099486137/10000000000000) (46555498028269/50000000000000) (36473860209917/100000000000000) (18236930181301/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/32768) = (6117/16384) by norm_num] at h9
  have h10 := trig_dbl (6117/16384) (9311099486137/10000000000000) (46555498028269/50000000000000) (36473860209917/100000000000000) (18236930181301/50000000000000) (4334828682037/5000000000000) (86696575866407/100000000000000) (1834828682037/2500000000000) (36696575866407/50000000000000) (33961174105799/50000000000000) (3396117468389/5000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/16384) = (6117/8192) by norm_num] at h10
  have h11 := trig_dbl (6117/8192) (1834828682037/2500000000000) (36696575866407/50000000000000) (33961174105799/50000000000000) (3396117468389/5000000000000) (5386554067881/10000000000000) (53865547212759/100000000000000) (386554067881/5000000000000) (3865547212759/50000000000000) (19940139623991/20000000000000) (49850352931987/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/8192) = (6117/4096) by norm_num] at h11
  have h12 := trig_dbl (6117/4096) (386554067881/5000000000000) (3865547212759/50000000000000) (19940139623991/20000000000000) (49850352931987/50000000000000) (597696189581/100000000000000) (597698210163/100000000000000) (-49402303810419/50000000000000) (-49402301789837/50000000000000) (15415884171537/100000000000000) (1926988928313/12500000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/4096) = (6117/2048) by norm_num] at h12
  have h13 := trig_dbl (6117/2048) (-49402303810419/50000000000000) (-49402301789837/50000000000000) (15415884171537/100000000000000) (1926988928313/12500000000000) (19524699377073/20000000000000) (48811752435539/50000000000000) (9524699377073/10000000000000) (23811752435539/25000000000000) (-30463261592267/100000000000000) (-30463206487977/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6117/2048) = (6117/1024) by norm_num] at h13
  exact h13

theorem cs_72 : ((-8506956048381/12500000000000) ≤ Real.cos (4059/1024) ∧ Real.cos (4059/1024) ≤ (-34027807654873/50000000000000)) ∧ ((-73269601394843/100000000000000) ≤ Real.sin (4059/1024) ∧ Real.sin (4059/1024) ≤ (-36634773948587/50000000000000)) := by
  have h0 := trig_base (4059/4194304) (49999976586931/50000000000000) (6249997073367/6250000000000) (96774086147/100000000000000) (96774086157/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (4059/4194304) (49999976586931/50000000000000) (6249997073367/6250000000000) (96774086147/100000000000000) (96774086157/100000000000000) (19999981269549/20000000000000) (49999953173883/50000000000000) (9999981269549/10000000000000) (24999953173883/25000000000000) (96774040831/50000000000000) (193548081683/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4059/4194304) = (4059/2097152) by norm_num] at h1
  have h2 := trig_dbl (4059/2097152) (9999981269549/10000000000000) (24999953173883/25000000000000) (96774040831/50000000000000) (193548081683/100000000000000) (9999962539133/10000000000000) (19999925078283/20000000000000) (4999962539133/5000000000000) (9999925078283/10000000000000) (15483817531/4000000000000) (193547719159/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4059/2097152) = (4059/1048576) by norm_num] at h2
  have h3 := trig_dbl (4059/1048576) (4999962539133/5000000000000) (9999925078283/10000000000000) (15483817531/4000000000000) (193547719159/50000000000000) (99998501570933/100000000000000) (49999250785637/50000000000000) (49998501570933/50000000000000) (24999250785637/25000000000000) (774185076177/100000000000000) (387092538133/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4059/1048576) = (4059/524288) by norm_num] at h3
  have h4 := trig_dbl (4059/524288) (49998501570933/50000000000000) (24999250785637/25000000000000) (774185076177/100000000000000) (387092538133/50000000000000) (99994006373543/100000000000000) (24998501593727/25000000000000) (49994006373543/50000000000000) (12498501593727/12500000000000) (1548323749897/100000000000000) (774161875043/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4059/524288) = (4059/262144) by norm_num] at h4
  have h5 := trig_dbl (4059/262144) (49994006373543/50000000000000) (12498501593727/12500000000000) (1548323749897/100000000000000) (774161875043/50000000000000) (49988013465557/50000000000000) (49988013468287/50000000000000) (24988013465557/25000000000000) (24988013468287/25000000000000) (1548138148413/50000000000000) (3096276297289/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4059/262144) = (4059/131072) by norm_num] at h5
  have h6 := trig_dbl (4059/131072) (24988013465557/25000000000000) (24988013468287/25000000000000) (1548138148413/50000000000000) (3096276297289/100000000000000) (99904130712777/100000000000000) (99904130734607/100000000000000) (49904130712777/50000000000000) (49904130734607/50000000000000) (6189583503853/100000000000000) (386848969091/6250000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4059/131072) = (4059/65536) by norm_num] at h6
  have h7 := trig_dbl (4059/65536) (49904130712777/50000000000000) (49904130734607/50000000000000) (6189583503853/100000000000000) (386848969091/6250000000000) (99616890487917/100000000000000) (9961689057507/10000000000000) (49616890487917/50000000000000) (4961689057507/5000000000000) (12355431369357/100000000000000) (6177715688981/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4059/65536) = (4059/32768) by norm_num] at h7
  have h8 := trig_dbl (4059/32768) (49616890487917/50000000000000) (4961689057507/5000000000000) (12355431369357/100000000000000) (6177715688981/50000000000000) (98473432867597/100000000000000) (98473433213539/100000000000000) (48473432867597/50000000000000) (48473433213539/50000000000000) (12260761703687/50000000000000) (12260761733763/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4059/32768) = (4059/16384) by norm_num] at h8
  have h9 := trig_dbl (4059/16384) (48473432867597/50000000000000) (48473433213539/50000000000000) (12260761703687/50000000000000) (12260761733763/50000000000000) (93986947758777/100000000000000) (46993474550149/50000000000000) (43986947758777/50000000000000) (21993474550149/25000000000000) (23772848373971/50000000000000) (9509139440779/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4059/16384) = (4059/8192) by norm_num] at h9
  have h10 := trig_dbl (4059/8192) (43986947758777/50000000000000) (21993474550149/25000000000000) (23772848373971/50000000000000) (9509139440779/20000000000000) (15478812585067/20000000000000) (77394067646089/100000000000000) (5478812585067/10000000000000) (27394067646089/50000000000000) (16731120632051/20000000000000) (83655606513837/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4059/8192) = (4059/4096) by norm_num] at h10
  have h11 := trig_dbl (4059/4096) (5478812585067/10000000000000) (27394067646089/50000000000000) (16731120632051/20000000000000) (83655606513837/100000000000000) (1876086708893/6250000000000) (30017397687941/100000000000000) (-1248913291107/3125000000000) (-19982602312059/50000000000000) (18333334856231/20000000000000) (91666693752587/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4059/4096) = (4059/2048) by norm_num] at h11
  have h12 := trig_dbl (4059/2048) (-1248913291107/3125000000000) (-19982602312059/50000000000000) (18333334856231/20000000000000) (91666693752587/100000000000000) (3993043951619/25000000000000) (15972192345127/100000000000000) (-8506956048381/12500000000000) (-34027807654873/50000000000000) (-73269601394843/100000000000000) (-36634773948587/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4059/2048) = (4059/1024) by norm_num] at h12
  exact h12

theorem cs_73 : ((12499998615751/12500000000000) ≤ Real.cos (12867/2048) ∧ Real.cos (12867/2048) ≤ (9999998895449/10000000000000)) ∧ ((-9412326983/20000000000000) ≤ Real.sin (12867/2048) ∧ Real.sin (12867/2048) ≤ (-23500549177/50000000000000)) := by
  have h0 := trig_base (12867/16777216) (99999970590689/100000000000000) (49999985295347/50000000000000) (4793330557/6250000000000) (19173322229/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (12867/16777216) (99999970590689/100000000000000) (49999985295347/50000000000000) (4793330557/6250000000000) (19173322229/25000000000000) (49999970590693/50000000000000) (99999941181397/100000000000000) (24999970590693/25000000000000) (49999941181397/50000000000000) (76693266357/50000000000000) (153386532723/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12867/16777216) = (12867/8388608) by norm_num] at h1
  have h2 := trig_dbl (12867/8388608) (24999970590693/25000000000000) (49999941181397/50000000000000) (76693266357/50000000000000) (153386532723/100000000000000) (49999882362841/50000000000000) (99999764725727/100000000000000) (24999882362841/25000000000000) (49999764725727/50000000000000) (76693176137/25000000000000) (306772704567/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12867/8388608) = (12867/4194304) by norm_num] at h2
  have h3 := trig_dbl (12867/4194304) (24999882362841/25000000000000) (49999764725727/50000000000000) (76693176137/25000000000000) (306772704567/100000000000000) (49999529452471/50000000000000) (99999058905123/100000000000000) (24999529452471/25000000000000) (49999058905123/50000000000000) (306771261033/50000000000000) (122708504421/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12867/4194304) = (12867/2097152) by norm_num] at h3
  have h4 := trig_dbl (12867/2097152) (24999529452471/25000000000000) (49999058905123/50000000000000) (306771261033/50000000000000) (122708504421/20000000000000) (49998117827597/50000000000000) (99996235655919/100000000000000) (24998117827597/25000000000000) (49996235655919/50000000000000) (613530974029/50000000000000) (613530974071/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12867/2097152) = (12867/1048576) by norm_num] at h4
  have h5 := trig_dbl (12867/1048576) (24998117827597/25000000000000) (49996235655919/50000000000000) (613530974029/50000000000000) (613530974071/50000000000000) (99984943187587/100000000000000) (12498117898811/12500000000000) (49984943187587/50000000000000) (6248117898811/6250000000000) (490787826549/20000000000000) (2453939132949/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12867/1048576) = (12867/524288) by norm_num] at h5
  have h6 := trig_dbl (12867/524288) (49984943187587/50000000000000) (6248117898811/6250000000000) (490787826549/20000000000000) (2453939132949/100000000000000) (24984945454663/25000000000000) (99939781830253/100000000000000) (12484945454663/12500000000000) (49939781830253/50000000000000) (2453200162721/50000000000000) (981280065227/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12867/524288) = (12867/262144) by norm_num] at h6
  have h7 := trig_dbl (12867/262144) (12484945454663/12500000000000) (49939781830253/50000000000000) (2453200162721/50000000000000) (981280065227/20000000000000) (49879636161891/50000000000000) (99759272370131/100000000000000) (24879636161891/25000000000000) (49759272370131/50000000000000) (9800982470701/100000000000000) (9800982474363/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12867/262144) = (12867/131072) by norm_num] at h7
  have h8 := trig_dbl (12867/131072) (24879636161891/25000000000000) (49759272370131/50000000000000) (9800982470701/100000000000000) (9800982474363/100000000000000) (99039407287691/100000000000000) (24759851868049/25000000000000) (49039407287691/50000000000000) (12259851868049/12500000000000) (2438448779001/12500000000000) (19507590257469/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12867/131072) = (12867/65536) by norm_num] at h8
  have h9 := trig_dbl (12867/65536) (49039407287691/50000000000000) (12259851868049/12500000000000) (2438448779001/12500000000000) (19507590257469/100000000000000) (96194538685121/100000000000000) (96194539408963/100000000000000) (46194538685121/50000000000000) (46194539408963/50000000000000) (298950207059/781250000000) (38265626697467/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12867/65536) = (12867/32768) by norm_num] at h9
  have h10 := trig_dbl (12867/32768) (46194538685121/50000000000000) (46194539408963/50000000000000) (298950207059/781250000000) (38265626697467/100000000000000) (17071483234649/20000000000000) (341429675393/400000000000) (7071483234649/10000000000000) (141429675393/200000000000) (17676629638287/25000000000000) (70706520019393/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12867/32768) = (12867/16384) by norm_num] at h10
  have h11 := trig_dbl (12867/16384) (7071483234649/10000000000000) (141429675393/200000000000) (17676629638287/25000000000000) (70706520019393/100000000000000) (50005875137921/100000000000000) (6250735338053/12500000000000) (5875137921/50000000000000) (735338053/6250000000000) (24999998026449/25000000000000) (20000000349023/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12867/16384) = (12867/8192) by norm_num] at h11
  have h12 := trig_dbl (12867/8192) (5875137921/50000000000000) (735338053/6250000000000) (24999998026449/25000000000000) (20000000349023/20000000000000) (1380689/100000000000000) (1384249/100000000000000) (-49999998619311/50000000000000) (-49999998615751/50000000000000) (5875137457/25000000000000) (23530818107/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12867/8192) = (12867/4096) by norm_num] at h12
  have h13 := trig_dbl (12867/4096) (-49999998619311/50000000000000) (-49999998615751/50000000000000) (5875137457/25000000000000) (23530818107/100000000000000) (24999998615751/25000000000000) (19999998895449/20000000000000) (12499998615751/12500000000000) (9999998895449/10000000000000) (-9412326983/20000000000000) (-23500549177/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12867/4096) = (12867/2048) by norm_num] at h13
  exact h13

theorem cs_74 : ((-28986408376041/50000000000000) ≤ Real.cos (16769/4096) ∧ Real.cos (16769/4096) ≤ (-28986390567703/50000000000000)) ∧ ((-1629620665377/2000000000000) ≤ Real.sin (16769/4096) ∧ Real.sin (16769/4096) ≤ (-16296196170847/20000000000000)) := by
  have h0 := trig_base (16769/33554432) (99999987512239/100000000000000) (99999987512241/100000000000000) (49975512331/100000000000000) (12493878083/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (16769/33554432) (99999987512239/100000000000000) (99999987512241/100000000000000) (49975512331/100000000000000) (12493878083/25000000000000) (99999975024479/100000000000000) (24999993756121/25000000000000) (49999975024479/50000000000000) (12499993756121/12500000000000) (4997550609/5000000000000) (99951012183/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16769/33554432) = (16769/16777216) by norm_num] at h1
  have h2 := trig_dbl (16769/16777216) (49999975024479/50000000000000) (12499993756121/12500000000000) (4997550609/5000000000000) (99951012183/100000000000000) (4999995004897/5000000000000) (99999900097961/100000000000000) (2499995004897/2500000000000) (49999900097961/50000000000000) (99950962253/50000000000000) (199901924513/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16769/16777216) = (16769/8388608) by norm_num] at h2
  have h3 := trig_dbl (16769/8388608) (2499995004897/2500000000000) (49999900097961/50000000000000) (99950962253/50000000000000) (199901924513/100000000000000) (99999600392159/100000000000000) (24999900098061/25000000000000) (49999600392159/50000000000000) (12499900098061/12500000000000) (399803050187/100000000000000) (199901525101/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16769/8388608) = (16769/4194304) by norm_num] at h3
  have h4 := trig_dbl (16769/4194304) (49999600392159/50000000000000) (12499900098061/12500000000000) (399803050187/100000000000000) (199901525101/50000000000000) (99998401575023/100000000000000) (24999600393841/25000000000000) (49998401575023/50000000000000) (12499600393841/12500000000000) (199899927449/25000000000000) (799599709829/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16769/4194304) = (16769/2097152) by norm_num] at h4
  have h5 := trig_dbl (16769/2097152) (49998401575023/50000000000000) (12499600393841/12500000000000) (199899927449/25000000000000) (799599709829/100000000000000) (9999360640229/10000000000000) (19998721280731/20000000000000) (4999360640229/5000000000000) (9998721280731/10000000000000) (799574147793/50000000000000) (1599148295663/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16769/2097152) = (16769/1048576) by norm_num] at h5
  have h6 := trig_dbl (16769/1048576) (4999360640229/5000000000000) (9998721280731/10000000000000) (799574147793/50000000000000) (1599148295663/100000000000000) (99974427244283/100000000000000) (99974427249743/100000000000000) (49974427244283/50000000000000) (49974427249743/50000000000000) (199867976171/6250000000000) (3197887618979/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16769/1048576) = (16769/524288) by norm_num] at h6
  have h7 := trig_dbl (16769/524288) (49974427244283/50000000000000) (49974427249743/50000000000000) (199867976171/6250000000000) (3197887618979/100000000000000) (19979547027153/20000000000000) (19979547031519/20000000000000) (9979547027153/10000000000000) (9979547031519/10000000000000) (1598126021379/25000000000000) (6392504086701/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16769/524288) = (16769/262144) by norm_num] at h7
  have h8 := trig_dbl (16769/262144) (9979547027153/10000000000000) (9979547031519/10000000000000) (1598126021379/25000000000000) (6392504086701/100000000000000) (49795679433579/50000000000000) (995913589543/1000000000000) (24795679433579/25000000000000) (495913589543/500000000000) (6379429514267/50000000000000) (12758859036483/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16769/262144) = (16769/131072) by norm_num] at h8
  have h9 := trig_dbl (16769/131072) (24795679433579/25000000000000) (495913589543/500000000000) (6379429514267/50000000000000) (12758859036483/100000000000000) (1967442299433/2000000000000) (9837211531737/10000000000000) (967442299433/1000000000000) (4837211531737/5000000000000) (1265458313639/5000000000000) (12654583166511/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16769/131072) = (16769/65536) by norm_num] at h9
  have h10 := trig_dbl (16769/65536) (967442299433/1000000000000) (4837211531737/5000000000000) (1265458313639/5000000000000) (12654583166511/50000000000000) (93594460273221/100000000000000) (46797230805539/50000000000000) (43594460273221/50000000000000) (21797230805539/25000000000000) (2448515801567/5000000000000) (24485158248949/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16769/65536) = (16769/32768) by norm_num] at h10
  have h11 := trig_dbl (16769/32768) (43594460273221/50000000000000) (21797230805539/25000000000000) (2448515801567/5000000000000) (24485158248949/50000000000000) (76019078660537/100000000000000) (76019083326391/100000000000000) (26019078660537/50000000000000) (26019083326391/50000000000000) (85393379871813/100000000000000) (85393383305999/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16769/32768) = (16769/16384) by norm_num] at h11
  have h12 := trig_dbl (16769/16384) (26019078660537/50000000000000) (26019083326391/50000000000000) (85393379871813/100000000000000) (85393383305999/100000000000000) (846240567929/3125000000000) (6769926971457/25000000000000) (-716259432071/1562500000000) (-5730073028543/12500000000000) (11109285339869/12500000000000) (1777486044609/2000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16769/16384) = (16769/8192) by norm_num] at h12
  have h13 := trig_dbl (16769/8192) (-716259432071/1562500000000) (-5730073028543/12500000000000) (11109285339869/12500000000000) (1777486044609/2000000000000) (21013591623959/100000000000000) (21013609432297/100000000000000) (-28986408376041/50000000000000) (-28986390567703/50000000000000) (-1629620665377/2000000000000) (-16296196170847/20000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16769/8192) = (16769/4096) by norm_num] at h13
  exact h13

theorem cs_75 : ((48947089463203/50000000000000) ≤ Real.cos (13289/2048) ∧ Real.cos (13289/2048) ≤ (24473547722799/25000000000000)) ∧ ((20413899572229/100000000000000) ≤ Real.sin (13289/2048) ∧ Real.sin (13289/2048) ≤ (10206980168151/50000000000000)) := by
  have h0 := trig_base (13289/16777216) (12499996078747/12500000000000) (99999968629981/100000000000000) (79208604157/100000000000000) (39604302081/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (13289/16777216) (12499996078747/12500000000000) (99999968629981/100000000000000) (79208604157/100000000000000) (39604302081/50000000000000) (99999937259961/100000000000000) (24999984314993/25000000000000) (49999937259961/50000000000000) (12499984314993/12500000000000) (79208579309/50000000000000) (158417158629/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13289/16777216) = (13289/8388608) by norm_num] at h1
  have h2 := trig_dbl (13289/8388608) (49999937259961/50000000000000) (12499984314993/12500000000000) (79208579309/50000000000000) (158417158629/100000000000000) (99999749040001/100000000000000) (49999874520023/50000000000000) (49999749040001/50000000000000) (24999874520023/25000000000000) (39604239959/12500000000000) (63366783939/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13289/8388608) = (13289/4194304) by norm_num] at h2
  have h3 := trig_dbl (13289/4194304) (49999749040001/50000000000000) (24999874520023/25000000000000) (39604239959/12500000000000) (63366783939/20000000000000) (99998996162523/100000000000000) (6249937260169/6250000000000) (49998996162523/50000000000000) (3124937260169/3125000000000) (316832329419/50000000000000) (126732931777/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13289/4194304) = (13289/2097152) by norm_num] at h3
  have h4 := trig_dbl (13289/2097152) (49998996162523/50000000000000) (3124937260169/3125000000000) (316832329419/50000000000000) (126732931777/20000000000000) (99995984690399/100000000000000) (24998996172781/25000000000000) (49995984690399/50000000000000) (12498996172781/12500000000000) (633651936911/50000000000000) (633651936961/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13289/2097152) = (13289/1048576) by norm_num] at h4
  have h5 := trig_dbl (13289/1048576) (49995984690399/50000000000000) (12498996172781/12500000000000) (633651936911/50000000000000) (633651936961/50000000000000) (12497992425813/12500000000000) (19996787881881/20000000000000) (6247992425813/6250000000000) (9996787881881/10000000000000) (2534404202947/100000000000000) (506880840637/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13289/1048576) = (13289/524288) by norm_num] at h5
  have h6 := trig_dbl (13289/524288) (6247992425813/6250000000000) (9996787881881/10000000000000) (2534404202947/100000000000000) (506880840637/20000000000000) (49967883971861/50000000000000) (99935767955323/100000000000000) (24967883971861/25000000000000) (49935767955323/50000000000000) (5067180244467/100000000000000) (2533590122619/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13289/524288) = (13289/262144) by norm_num] at h6
  have h7 := trig_dbl (13289/262144) (24967883971861/25000000000000) (49935767955323/50000000000000) (5067180244467/100000000000000) (2533590122619/50000000000000) (9974323680517/10000000000000) (19948647370303/20000000000000) (4974323680517/5000000000000) (9948647370303/10000000000000) (2530335368167/25000000000000) (10121341476561/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13289/262144) = (13289/131072) by norm_num] at h7
  have h8 := trig_dbl (13289/131072) (4974323680517/5000000000000) (9948647370303/10000000000000) (2530335368167/25000000000000) (10121341476561/100000000000000) (3092987009819/3125000000000) (98975584498637/100000000000000) (1530487009819/1562500000000) (48975584498637/50000000000000) (5034682856609/25000000000000) (10069365726473/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13289/131072) = (13289/65536) by norm_num] at h8
  have h9 := trig_dbl (13289/65536) (1530487009819/1562500000000) (48975584498637/50000000000000) (5034682856609/25000000000000) (10069365726473/50000000000000) (95944314356723/100000000000000) (47972157539663/50000000000000) (45944314356723/50000000000000) (22972157539663/25000000000000) (4931530694783/12500000000000) (7890449151753/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13289/65536) = (13289/32768) by norm_num] at h9
  have h10 := trig_dbl (13289/32768) (45944314356723/50000000000000) (22972157539663/25000000000000) (4931530694783/12500000000000) (7890449151753/20000000000000) (675481606947/800000000000) (5277200220271/6250000000000) (275481606947/400000000000) (2152200220271/3125000000000) (725042548803/1000000000000) (72504256389109/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13289/32768) = (13289/16384) by norm_num] at h10
  have h11 := trig_dbl (13289/16384) (275481606947/400000000000) (2152200220271/3125000000000) (725042548803/1000000000000) (72504256389109/100000000000000) (47431322353813/100000000000000) (23715664835249/50000000000000) (-2568677646187/50000000000000) (-1284335164751/25000000000000) (99867943224599/100000000000000) (19973590601117/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13289/16384) = (13289/8192) by norm_num] at h11
  have h12 := trig_dbl (13289/8192) (-2568677646187/50000000000000) (-1284335164751/25000000000000) (99867943224599/100000000000000) (19973590601117/20000000000000) (131961345233/50000000000000) (263924194001/100000000000000) (-24868038654767/25000000000000) (-49736075805999/50000000000000) (-10261143138237/100000000000000) (-1282639113147/12500000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13289/8192) = (13289/4096) by norm_num] at h12
  have h13 := trig_dbl (13289/4096) (-24868038654767/25000000000000) (-49736075805999/50000000000000) (-10261143138237/100000000000000) (-1282639113147/12500000000000) (98947089463203/100000000000000) (49473547722799/50000000000000) (48947089463203/50000000000000) (24473547722799/25000000000000) (20413899572229/100000000000000) (10206980168151/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13289/4096) = (13289/2048) by norm_num] at h13
  exact h13

theorem cs_76 : ((-6315731318863/10000000000000) ≤ Real.cos (8251/2048) ∧ Real.cos (8251/2048) ≤ (-31578639374453/50000000000000)) ∧ ((-77531670448591/100000000000000) ≤ Real.sin (8251/2048) ∧ Real.sin (8251/2048) ≤ (-77531617476977/100000000000000)) := by
  have h0 := trig_base (8251/16777216) (99999987906739/100000000000000) (99999987906741/100000000000000) (49179790421/100000000000000) (24589895211/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (8251/16777216) (99999987906739/100000000000000) (99999987906741/100000000000000) (49179790421/100000000000000) (24589895211/50000000000000) (99999975813479/100000000000000) (24999993953371/25000000000000) (49999975813479/50000000000000) (12499993953371/12500000000000) (98359568947/100000000000000) (1967191379/2000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/16777216) = (8251/8388608) by norm_num] at h1
  have h2 := trig_dbl (8251/8388608) (49999975813479/50000000000000) (12499993953371/12500000000000) (98359568947/100000000000000) (1967191379/2000000000000) (99999903253939/100000000000000) (2499997581349/2500000000000) (49999903253939/50000000000000) (1249997581349/1250000000000) (98359521367/50000000000000) (196719042741/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/8388608) = (8251/4194304) by norm_num] at h2
  have h3 := trig_dbl (8251/4194304) (49999903253939/50000000000000) (1249997581349/1250000000000) (98359521367/50000000000000) (196719042741/100000000000000) (9999961301613/10000000000000) (19999922603243/20000000000000) (4999961301613/5000000000000) (9999922603243/10000000000000) (98359331049/25000000000000) (393437324211/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/4194304) = (8251/2097152) by norm_num] at h3
  have h4 := trig_dbl (8251/2097152) (4999961301613/5000000000000) (9999922603243/10000000000000) (98359331049/25000000000000) (393437324211/100000000000000) (9999845207051/10000000000000) (99998452070851/100000000000000) (4999845207051/5000000000000) (49998452070851/50000000000000) (196717139559/25000000000000) (196717139567/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/2097152) = (8251/1048576) by norm_num] at h4
  have h5 := trig_dbl (8251/1048576) (4999845207051/5000000000000) (49998452070851/50000000000000) (196717139559/25000000000000) (196717139567/25000000000000) (99993808377883/100000000000000) (6249613023703/6250000000000) (49993808377883/50000000000000) (3124613023703/3125000000000) (157368839579/10000000000000) (314737679173/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/1048576) = (8251/524288) by norm_num] at h5
  have h6 := trig_dbl (8251/524288) (49993808377883/50000000000000) (3124613023703/3125000000000) (157368839579/10000000000000) (314737679173/20000000000000) (99975235044979/100000000000000) (99975235050439/100000000000000) (49975235044979/50000000000000) (49975235050439/50000000000000) (24585836283/781250000000) (3146987044461/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/524288) = (8251/262144) by norm_num] at h6
  have h7 := trig_dbl (8251/262144) (49975235044979/50000000000000) (49975235050439/50000000000000) (24585836283/781250000000) (3146987044461/100000000000000) (19980192942407/20000000000000) (49950482366933/50000000000000) (9980192942407/10000000000000) (24950482366933/25000000000000) (6290856688743/100000000000000) (1258171337981/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/262144) = (8251/131072) by norm_num] at h7
  have h8 := trig_dbl (8251/131072) (9980192942407/10000000000000) (24950482366933/25000000000000) (6290856688743/100000000000000) (1258171337981/20000000000000) (9960425116767/10000000000000) (49802125627411/50000000000000) (4960425116767/5000000000000) (24802125627411/25000000000000) (12556792705337/100000000000000) (12556792713151/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/131072) = (8251/65536) by norm_num] at h8
  have h9 := trig_dbl (8251/65536) (4960425116767/5000000000000) (24802125627411/25000000000000) (12556792705337/100000000000000) (12556792713151/100000000000000) (98423269356211/100000000000000) (98423269702061/100000000000000) (48423269356211/50000000000000) (48423269702061/50000000000000) (6228702992159/25000000000000) (4982962405583/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/65536) = (8251/32768) by norm_num] at h9
  have h10 := trig_dbl (8251/32768) (48423269356211/50000000000000) (48423269702061/50000000000000) (6228702992159/25000000000000) (4982962405583/20000000000000) (46896260302883/50000000000000) (46896260972771/50000000000000) (21896260302883/25000000000000) (21896260972771/25000000000000) (6032283254583/12500000000000) (12064566624039/25000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/32768) = (8251/16384) by norm_num] at h10
  have h11 := trig_dbl (8251/16384) (21896260302883/25000000000000) (21896260972771/25000000000000) (6032283254583/12500000000000) (12064566624039/25000000000000) (76711394440257/100000000000000) (4794462445877/6250000000000) (26711394440257/50000000000000) (1669462445877/3125000000000) (16906808878473/20000000000000) (8453404778347/10000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/16384) = (8251/8192) by norm_num] at h11
  have h12 := trig_dbl (8251/8192) (26711394440257/50000000000000) (1669462445877/3125000000000) (16906808878473/20000000000000) (8453404778347/10000000000000) (28539943717719/100000000000000) (28539953747903/100000000000000) (-21460056282281/50000000000000) (-21460046252097/50000000000000) (45160444067893/50000000000000) (18064181526077/20000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/8192) = (8251/4096) by norm_num] at h12
  have h13 := trig_dbl (8251/4096) (-21460056282281/50000000000000) (-21460046252097/50000000000000) (45160444067893/50000000000000) (18064181526077/20000000000000) (3684268681137/20000000000000) (18421360625547/100000000000000) (-6315731318863/10000000000000) (-31578639374453/50000000000000) (-77531670448591/100000000000000) (-77531617476977/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8251/4096) = (8251/2048) by norm_num] at h13
  exact h13

theorem cs_77 : ((24868640128519/25000000000000) ≤ Real.cos (6539/1024) ∧ Real.cos (6539/1024) ≤ (4973728330589/5000000000000)) ∧ ((5118851890157/50000000000000) ≤ Real.sin (6539/1024) ∧ Real.sin (6539/1024) ≤ (10237764375067/100000000000000)) := by
  have h0 := trig_base (6539/8388608) (99999969618241/100000000000000) (49999984809123/50000000000000) (77950946541/100000000000000) (15590189309/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (6539/8388608) (99999969618241/100000000000000) (49999984809123/50000000000000) (77950946541/100000000000000) (15590189309/20000000000000) (99999939236491/100000000000000) (49999969618251/50000000000000) (49999939236491/50000000000000) (24999969618251/25000000000000) (38975461429/25000000000000) (6236073829/4000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/8388608) = (6539/4194304) by norm_num] at h1
  have h2 := trig_dbl (6539/4194304) (49999939236491/50000000000000) (24999969618251/25000000000000) (38975461429/25000000000000) (6236073829/4000000000000) (99999756946111/100000000000000) (24999939236539/25000000000000) (49999756946111/50000000000000) (12499939236539/12500000000000) (155901656253/50000000000000) (12472132501/4000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/4194304) = (6539/2097152) by norm_num] at h2
  have h3 := trig_dbl (6539/2097152) (49999756946111/50000000000000) (12499939236539/12500000000000) (155901656253/50000000000000) (12472132501/4000000000000) (99999027786807/100000000000000) (24999756946747/25000000000000) (49999027786807/50000000000000) (12499756946747/12500000000000) (623603593611/100000000000000) (623603593651/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/2097152) = (6539/1048576) by norm_num] at h3
  have h4 := trig_dbl (6539/1048576) (49999027786807/50000000000000) (12499756946747/12500000000000) (623603593611/100000000000000) (623603593651/100000000000000) (19999222237007/20000000000000) (624975694911/625000000000) (9999222237007/10000000000000) (312475694911/312500000000) (311795734049/25000000000000) (1247182936281/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/1048576) = (6539/524288) by norm_num] at h4
  have h5 := trig_dbl (6539/524288) (9999222237007/10000000000000) (312475694911/312500000000) (311795734049/25000000000000) (1247182936281/100000000000000) (19996889069011/20000000000000) (24996111336989/25000000000000) (9996889069011/10000000000000) (12496111336989/12500000000000) (498834373969/20000000000000) (623542967513/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/524288) = (6539/262144) by norm_num] at h5
  have h6 := trig_dbl (6539/262144) (9996889069011/10000000000000) (12496111336989/12500000000000) (498834373969/20000000000000) (623542967513/25000000000000) (99937791058111/100000000000000) (99937791069713/100000000000000) (49937791058111/50000000000000) (49937791069713/50000000000000) (4986791900377/100000000000000) (4986791901081/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/262144) = (6539/131072) by norm_num] at h6
  have h7 := trig_dbl (6539/131072) (49937791058111/50000000000000) (49937791069713/50000000000000) (4986791900377/100000000000000) (4986791901081/100000000000000) (49875659515271/50000000000000) (99751319076893/100000000000000) (24875659515271/25000000000000) (49751319076893/50000000000000) (2490293719713/25000000000000) (9961174882573/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/131072) = (6539/65536) by norm_num] at h7
  have h8 := trig_dbl (6539/65536) (24875659515271/25000000000000) (49751319076893/50000000000000) (2490293719713/25000000000000) (9961174882573/100000000000000) (1980154996223/2000000000000) (99007749995633/100000000000000) (980154996223/1000000000000) (49007749995633/50000000000000) (19823263572671/100000000000000) (3964652719709/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/65536) = (6539/32768) by norm_num] at h8
  have h9 := trig_dbl (6539/32768) (980154996223/1000000000000) (49007749995633/50000000000000) (19823263572671/100000000000000) (3964652719709/20000000000000) (9607038166209/10000000000000) (96070382385379/100000000000000) (4607038166209/5000000000000) (46070382385379/50000000000000) (38859741664397/100000000000000) (19429870930701/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/32768) = (6539/16384) by norm_num] at h9
  have h10 := trig_dbl (6539/16384) (4607038166209/5000000000000) (46070382385379/50000000000000) (38859741664397/100000000000000) (19429870930701/50000000000000) (679193621277/800000000000) (42449602662701/50000000000000) (279193621277/400000000000) (17449602662701/25000000000000) (71611325190759/100000000000000) (71611326678077/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/16384) = (6539/8192) by norm_num] at h10
  have h11 := trig_dbl (6539/8192) (279193621277/400000000000) (17449602662701/25000000000000) (71611325190759/100000000000000) (71611326678077/100000000000000) (48718173851103/100000000000000) (48718181293783/100000000000000) (-1281826148897/50000000000000) (-1281818706217/50000000000000) (12495890752783/12500000000000) (49983567867253/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/8192) = (6539/4096) by norm_num] at h11
  have h12 := trig_dbl (6539/4096) (-1281826148897/50000000000000) (-1281818706217/50000000000000) (12495890752783/12500000000000) (49983567867253/50000000000000) (4107647989/6250000000000) (410769569/625000000000) (-3120892352011/3125000000000) (-312089230431/312500000000) (-2562809772297/50000000000000) (-5125589285683/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/4096) = (6539/2048) by norm_num] at h12
  have h13 := trig_dbl (6539/2048) (-3120892352011/3125000000000) (-312089230431/312500000000) (-2562809772297/50000000000000) (-5125589285683/100000000000000) (49868640128519/50000000000000) (9973728330589/10000000000000) (24868640128519/25000000000000) (4973728330589/5000000000000) (5118851890157/50000000000000) (10237764375067/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/2048) = (6539/1024) by norm_num] at h13
  exact h13

theorem cs_78 : ((-18166768608319/25000000000000) ≤ Real.cos (7985/2048) ∧ Real.cos (7985/2048) ≤ (-36333522940887/50000000000000)) ∧ ((-17174656823721/25000000000000) ≤ Real.sin (7985/2048) ∧ Real.sin (7985/2048) ≤ (-34349289202069/50000000000000)) := by
  have h0 := trig_base (7985/8388608) (99999954695631/100000000000000) (2499998867391/2500000000000) (95188603327/100000000000000) (11898575417/12500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (7985/8388608) (99999954695631/100000000000000) (2499998867391/2500000000000) (95188603327/100000000000000) (11898575417/12500000000000) (49999954695641/50000000000000) (99999909391301/100000000000000) (24999954695641/25000000000000) (49999909391301/50000000000000) (47594280101/25000000000000) (190377120423/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/8388608) = (7985/4194304) by norm_num] at h1
  have h2 := trig_dbl (7985/4194304) (24999954695641/25000000000000) (49999909391301/50000000000000) (47594280101/25000000000000) (190377120423/100000000000000) (6249977347841/6250000000000) (99999637565533/100000000000000) (3124977347841/3125000000000) (49999637565533/50000000000000) (190376775407/50000000000000) (190376775427/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/4194304) = (7985/2097152) by norm_num] at h2
  have h3 := trig_dbl (7985/2097152) (3124977347841/3125000000000) (49999637565533/50000000000000) (190376775407/50000000000000) (190376775427/50000000000000) (49999275133539/50000000000000) (99998550267387/100000000000000) (24999275133539/25000000000000) (49998550267387/50000000000000) (380750790849/50000000000000) (38075079089/5000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/2097152) = (7985/1048576) by norm_num] at h3
  have h4 := trig_dbl (7985/1048576) (24999275133539/25000000000000) (49998550267387/50000000000000) (380750790849/50000000000000) (38075079089/5000000000000) (99994201152381/100000000000000) (99994201153617/100000000000000) (49994201152381/50000000000000) (49994201153617/50000000000000) (1522959004439/100000000000000) (1522959004613/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/1048576) = (7985/524288) by norm_num] at h4
  have h5 := trig_dbl (7985/524288) (49994201152381/50000000000000) (49994201153617/50000000000000) (1522959004439/100000000000000) (1522959004613/100000000000000) (99976805954589/100000000000000) (99976805959533/100000000000000) (49976805954589/50000000000000) (49976805959533/50000000000000) (304556475259/10000000000000) (1522782376507/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/524288) = (7985/262144) by norm_num] at h5
  have h6 := trig_dbl (7985/262144) (49976805954589/50000000000000) (49976805959533/50000000000000) (304556475259/10000000000000) (1522782376507/50000000000000) (19981449067381/20000000000000) (99907245356673/100000000000000) (9981449067381/10000000000000) (49907245356673/50000000000000) (6088303946493/100000000000000) (6088303947943/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/262144) = (7985/131072) by norm_num] at h6
  have h7 := trig_dbl (7985/131072) (9981449067381/10000000000000) (49907245356673/50000000000000) (6088303946493/100000000000000) (6088303947943/100000000000000) (99629325484721/100000000000000) (99629325563647/100000000000000) (49629325484721/50000000000000) (49629325563647/50000000000000) (1215401914973/10000000000000) (37981309867/312500000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/131072) = (7985/65536) by norm_num] at h7
  have h8 := trig_dbl (7985/65536) (49629325484721/50000000000000) (49629325563647/50000000000000) (1215401914973/10000000000000) (37981309867/312500000000) (19704559584547/20000000000000) (98522798236099/100000000000000) (9704559584547/10000000000000) (48522798236099/50000000000000) (24127830893179/100000000000000) (3015978868357/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/65536) = (7985/32768) by norm_num] at h8
  have h9 := trig_dbl (7985/32768) (9704559584547/10000000000000) (48522798236099/50000000000000) (24127830893179/100000000000000) (3015978868357/12500000000000) (94178476730023/100000000000000) (94178477946447/100000000000000) (44178476730023/50000000000000) (44178477946447/50000000000000) (9365998901949/20000000000000) (1170749872909/2500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/32768) = (7985/16384) by norm_num] at h9
  have h10 := trig_dbl (7985/16384) (44178476730023/50000000000000) (44178477946447/50000000000000) (9365998901949/20000000000000) (1170749872909/2500000000000) (78069512247407/100000000000000) (78069516546589/100000000000000) (28069512247407/50000000000000) (28069516546589/50000000000000) (41377556454317/50000000000000) (41377557952893/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/16384) = (7985/8192) by norm_num] at h10
  have h11 := trig_dbl (7985/8192) (28069512247407/50000000000000) (28069516546589/50000000000000) (41377556454317/50000000000000) (41377557952893/50000000000000) (31515900712293/100000000000000) (3151591036637/10000000000000) (-18484099287707/50000000000000) (-1848408963363/5000000000000) (46457913106489/50000000000000) (18583168761859/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/8192) = (7985/4096) by norm_num] at h11
  have h12 := trig_dbl (7985/4096) (-18484099287707/50000000000000) (-1848408963363/5000000000000) (46457913106489/50000000000000) (18583168761859/20000000000000) (6833231391681/50000000000000) (13666477059113/100000000000000) (-18166768608319/25000000000000) (-36333522940887/50000000000000) (-17174656823721/25000000000000) (-34349289202069/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/4096) = (7985/2048) by norm_num] at h12
  exact h12

theorem cs_79 : ((9946488709687/10000000000000) ≤ Real.cos (791/128) ∧ Real.cos (791/128) ≤ (12433111541409/12500000000000)) ∧ ((-5165661647609/50000000000000) ≤ Real.sin (791/128) ∧ Real.sin (791/128) ≤ (-82650174257/800000000000)) := by
  have h0 := trig_base (791/1048576) (2499999288683/2500000000000) (24999992886831/25000000000000) (75435631271/100000000000000) (3017425251/4000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (791/1048576) (2499999288683/2500000000000) (24999992886831/25000000000000) (75435631271/100000000000000) (3017425251/4000000000000) (12499992886831/12500000000000) (99999943094657/100000000000000) (6249992886831/6250000000000) (49999943094657/50000000000000) (30174243923/20000000000000) (18858902453/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/1048576) = (791/524288) by norm_num] at h1
  have h2 := trig_dbl (791/524288) (6249992886831/6250000000000) (49999943094657/50000000000000) (30174243923/20000000000000) (18858902453/12500000000000) (99999772378721/100000000000000) (49999886189379/50000000000000) (49999772378721/50000000000000) (24999886189379/25000000000000) (150871047907/50000000000000) (301742095833/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/524288) = (791/262144) by norm_num] at h2
  have h3 := trig_dbl (791/262144) (49999772378721/50000000000000) (24999886189379/25000000000000) (150871047907/50000000000000) (301742095833/100000000000000) (24999772379239/25000000000000) (19999817903421/20000000000000) (12499772379239/12500000000000) (9999817903421/10000000000000) (603481444311/100000000000000) (12069628887/2000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/262144) = (791/131072) by norm_num] at h3
  have h4 := trig_dbl (791/131072) (12499772379239/12500000000000) (9999817903421/10000000000000) (603481444311/100000000000000) (12069628887/2000000000000) (99996358100983/100000000000000) (4999817905079/5000000000000) (49996358100983/50000000000000) (2499817905079/2500000000000) (1206940910237/100000000000000) (1206940910319/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/131072) = (791/65536) by norm_num] at h4
  have h5 := trig_dbl (791/65536) (49996358100983/50000000000000) (2499817905079/2500000000000) (1206940910237/100000000000000) (1206940910319/100000000000000) (99985432934469/100000000000000) (99985432936857/100000000000000) (49985432934469/50000000000000) (49985432936857/50000000000000) (2413705998197/100000000000000) (2413705998391/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/65536) = (791/32768) by norm_num] at h5
  have h6 := trig_dbl (791/32768) (49985432934469/50000000000000) (49985432936857/50000000000000) (2413705998197/100000000000000) (2413705998391/100000000000000) (99941740225851/100000000000000) (49970870117701/50000000000000) (49941740225851/50000000000000) (24970870117701/25000000000000) (301625348241/6250000000000) (193040222899/4000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/32768) = (791/16384) by norm_num] at h6
  have h7 := trig_dbl (791/16384) (49941740225851/50000000000000) (24970870117701/25000000000000) (301625348241/6250000000000) (193040222899/4000000000000) (19953419334291/20000000000000) (19953419341923/20000000000000) (9953419334291/10000000000000) (9953419341923/10000000000000) (385630586557/4000000000000) (4820382333503/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/16384) = (791/8192) by norm_num] at h7
  have h8 := trig_dbl (791/8192) (9953419334291/10000000000000) (9953419341923/10000000000000) (385630586557/4000000000000) (4820382333503/50000000000000) (99070556444237/100000000000000) (99070556596167/100000000000000) (49070556444237/50000000000000) (49070556596167/50000000000000) (4797928670163/25000000000000) (9595857350751/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/8192) = (791/4096) by norm_num] at h8
  have h9 := trig_dbl (791/4096) (49070556444237/50000000000000) (49070556596167/50000000000000) (4797928670163/25000000000000) (9595857350751/50000000000000) (96316780389881/100000000000000) (48158390493153/50000000000000) (46316780389881/50000000000000) (23158390493153/25000000000000) (7533984947989/20000000000000) (18834962448751/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/4096) = (791/2048) by norm_num] at h9
  have h10 := trig_dbl (791/2048) (46316780389881/50000000000000) (23158390493153/25000000000000) (7533984947989/20000000000000) (18834962448751/50000000000000) (42904882913689/50000000000000) (42904884018669/50000000000000) (17904882913689/25000000000000) (17904884018669/25000000000000) (13957997051867/20000000000000) (8723748306241/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/2048) = (791/1024) by norm_num] at h10
  have h11 := trig_dbl (791/1024) (17904882913689/25000000000000) (17904884018669/25000000000000) (13957997051867/20000000000000) (8723748306241/12500000000000) (10258714628893/20000000000000) (51293579475519/100000000000000) (258714628893/10000000000000) (1293579475519/50000000000000) (99966521169317/100000000000000) (24991632261009/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/1024) = (791/512) by norm_num] at h11
  have h12 := trig_dbl (791/512) (258714628893/10000000000000) (1293579475519/50000000000000) (99966521169317/100000000000000) (24991632261009/25000000000000) (66933259203/100000000000000) (3346695719/5000000000000) (-49933066740797/50000000000000) (-2496653304281/2500000000000) (646570035651/12500000000000) (517258600841/10000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/512) = (791/256) by norm_num] at h12
  have h13 := trig_dbl (791/256) (-49933066740797/50000000000000) (-2496653304281/2500000000000) (646570035651/12500000000000) (517258600841/10000000000000) (19946488709687/20000000000000) (24933111541409/25000000000000) (9946488709687/10000000000000) (12433111541409/12500000000000) (-5165661647609/50000000000000) (-82650174257/800000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/256) = (791/128) by norm_num] at h13
  exact h13

theorem rcx4_b0 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (0) ≤ τ) (h4 : τ ≤ (3/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (0) (3/8) (133/1024) (1300473803/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (0) (3/8) (211/1024) (211/1024) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (133/1024) _ _ _ _ (1300473803/10000000000) cs_0.1 cs_0.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (211/1024) _ _ _ _ (211/1024) cs_1.1 cs_1.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (5/8) (3/8) (10131559/15625000) (707106783/1000000000) (503267881/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (992301/1000000) (61517/500000) (-992301/2000000) (-2607801/8000000) (184551/4000000) (3469039/8000000) (10915311/2000000) (45022647/8000000) (-553653/800000) (-2436593/8000000) (-278247268067/500000000000) (-229579817/1000000000000) (4217627321027/1000000000000) (-71050001841/250000000000) (-556724115951/1000000000000) (3933427313663/1000000000000) (-992301/2000000) (-393663398649/1000000000000) (989783814607/1000000000000) (49984957979/500000000000) (4115297422787/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b1 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3/8) ≤ τ) (h4 : τ ≤ (3/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/8) (3/4) (1597/4096) (5198712299/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3/8) (3/4) (2531/4096) (1648314359/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1597/4096) _ _ _ _ (5198712299/40000000000) cs_2.1 cs_2.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (2531/4096) _ _ _ _ (1648314359/8000000000) cs_3.1 cs_3.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (3/4) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (466639/500000) (2871/8000) (-2656487/8000000) (-1113223/8000000) (8111793/16000000) (219849/250000) (42140857/8000000) (43684121/8000000) (-26340207/16000000) (-636927/500000) (-175148448273/500000000000) (126808237067/1000000000000) (64164299269/20000000000) (-129294243243/100000000000) (-223488659479/1000000000000) (95763626551/50000000000) (-2656487/8000000) (-79015173521/500000000000) (51620223099/100000000000) (6527752237/250000000000) (3721146844381/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b2 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3/8) ≤ τ) (h4 : τ ≤ (3/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/8) (3/4) (1597/4096) (5198712299/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3/8) (3/4) (2531/4096) (1648314359/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1597/4096) _ _ _ _ (5198712299/40000000000) cs_2.1 cs_2.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (2531/4096) _ _ _ _ (1648314359/8000000000) cs_3.1 cs_3.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (3/4) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (468023/500000) (43949/125000) (-444277/1600000) (-349293/4000000) (1931457/4000000) (53491/62500) (42708823/8000000) (22115811/4000000) (-6506751/4000000) (-19589/15625) (-73230574019/250000000000) (120774609087/1000000000000) (3251454639851/1000000000000) (-1277568466361/1000000000000) (-172147686989/1000000000000) (197388617349/100000000000) (-444277/1600000) (-116565980263/1000000000000) (496696755933/1000000000000) (10245765067/100000000000) (2861100756093/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b3 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (0) ≤ τ) (h4 : τ ≤ (3/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (0) (3/8) (133/1024) (1300473803/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (0) (3/8) (211/1024) (211/1024) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (133/1024) _ _ _ _ (1300473803/10000000000) cs_0.1 cs_0.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (211/1024) _ _ _ _ (211/1024) cs_1.1 cs_1.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (3/4) (3/8) (148650889/250000000) (648419779/1000000000) (54836417/125000000) (125816971/250000000) _ _ _ _ _ _ _ _ (992967/1000000) (3673/31250) (-2978901/8000000) (-816663/4000000) (3673/125000) (3331509/8000000) (8936703/1600000) (4602909/800000) (-84479/125000) (-2310219/8000000) (-41765102781/100000000000) (-220478129/1000000000000) (4316377555883/1000000000000) (-138766671093/500000000000) (-417871505939/1000000000000) (4038844213697/1000000000000) (-2978901/8000000) (-67739037383/250000000000) (885902982001/1000000000000) (242584207469/1000000000000) (904950073263/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b4 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3/8) ≤ τ) (h4 : τ ≤ (3/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/8) (3/4) (1597/4096) (5198712299/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3/8) (3/4) (2531/4096) (1648314359/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1597/4096) _ _ _ _ (5198712299/40000000000) cs_2.1 cs_2.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (2531/4096) _ _ _ _ (1648314359/8000000000) cs_3.1 cs_3.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (3/4) (3/4) (148650889/250000000) (648419779/1000000000) (54836417/125000000) (125816971/250000000) _ _ _ _ _ _ _ _ (234961/250000) (341309/1000000) (-359121/1600000) (84083/4000000) (70043/160000) (6662991/8000000) (43316907/8000000) (22640339/4000000) (-6440341/4000000) (-9719841/8000000) (-118388469231/500000000000) (109495266323/1000000000000) (1648874264799/500000000000) (-1264529190407/1000000000000) (-127281672139/1000000000000) (2033219339191/1000000000000) (-359121/1600000) (-2063298843/25000000000) (89195570829/200000000000) (5559811017/40000000000) (409655447799/25000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b5 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3/4) ≤ τ) (h4 : τ ≤ (15/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/4) (15/16) (599/1024) (2604022091/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3/4) (15/16) (3797/4096) (1030427369/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (599/1024) _ _ _ _ (2604022091/40000000000) cs_4.1 cs_4.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (3797/4096) _ _ _ _ (1030427369/10000000000) cs_5.1 cs_5.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (15/16) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (214563/250000) (513033/1000000) (-35481/800000) (1687731/16000000) (2778051/3200000) (4244511/4000000) (20420643/4000000) (84079923/16000000) (-35360913/16000000) (-8068281/4000000) (-7972884239/200000000000) (422842159481/1000000000000) (2538244000147/1000000000000) (-997693514491/500000000000) (191488869143/500000000000) (108571394233/200000000000) (-35481/800000) (259324862651/1000000000000) (73155118941/500000000000) (361283850533/1000000000000) (15544358587053/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b6 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (15/16) ≤ τ) (h4 : τ ≤ (9/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/16) (9/8) (183/256) (65018268469/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (15/16) (9/8) (4641/4096) (12888452543/125000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (183/256) _ _ _ _ (65018268469/1000000000000) cs_6.1 cs_6.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (4641/4096) _ _ _ _ (12888452543/125000000000) cs_7.1 cs_7.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (9/8) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (199133/250000) (60443/100000) (1347097/8000000) (331501/1000000) (1617899/1600000) (2396627/2000000) (39580633/8000000) (5110693/1000000) (-4184629/1600000) (-4856533/2000000) (116216983633/1000000000000) (74635848523/125000000000) (396778151993/250000000000) (-2638460234873/1000000000000) (713303771817/1000000000000) (-1051347626901/1000000000000) (1347097/8000000) (482997793769/1000000000000) (-151748959327/500000000000) (69577400023/200000000000) (30838097171073/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b7 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3/4) ≤ τ) (h4 : τ ≤ (15/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/4) (15/16) (599/1024) (2604022091/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3/4) (15/16) (3797/4096) (1030427369/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (599/1024) _ _ _ _ (2604022091/40000000000) cs_4.1 cs_4.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (3797/4096) _ _ _ _ (1030427369/10000000000) cs_5.1 cs_5.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (15/16) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (863391/1000000) (31521/62500) (1659/3200000) (1192347/8000000) (3346677/4000000) (16481217/16000000) (82893831/16000000) (8527023/1600000) (-8757387/4000000) (-31935039/16000000) (398488217/1000000000000) (203756681179/500000000000) (643970812969/250000000000) (-988344188261/500000000000) (16316474023/40000000000) (299597437677/500000000000) (1659/3200000) (264498110777/1000000000000) (37694441903/250000000000) (415794315889/1000000000000) (29723564087241/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b8 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (15/16) ≤ τ) (h4 : τ ≤ (9/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/16) (9/8) (183/256) (65018268469/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (15/16) (9/8) (4641/4096) (12888452543/125000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (183/256) _ _ _ _ (65018268469/1000000000000) cs_6.1 cs_6.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (4641/4096) _ _ _ _ (12888452543/125000000000) cs_7.1 cs_7.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (9/8) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (10041/12500) (74429/125000) (82713/400000) (368631/1000000) (488181/500000) (2328383/2000000) (402117/80000) (5188311/1000000) (-259623/100000) (-4816801/2000000) (71358301349/500000000000) (576523355967/1000000000000) (806208633121/500000000000) (-327391011991/125000000000) (143847991733/200000000000) (-503355414843/500000000000) (82713/400000) (466369412887/1000000000000) (-16957977609/62500000000) (401824271143/1000000000000) (11717820819279/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b9 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (9/8) ≤ τ) (h4 : τ ≤ (21/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/8) (21/16) (865/1024) (650291123/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (9/8) (21/16) (1371/1024) (103061441813/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (865/1024) _ _ _ _ (650291123/10000000000) cs_8.1 cs_8.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (1371/1024) _ _ _ _ (103061441813/1000000000000) cs_9.1 cs_9.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (21/16) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (726419/1000000) (343553/500000) (1639139/4000000) (9344293/16000000) (4471321/4000000) (20751647/16000000) (3814639/800000) (79080517/16000000) (-12019223/4000000) (-45210529/16000000) (245422798169/1000000000000) (152642060803/200000000000) (604591215517/1000000000000) (-404253883823/125000000000) (126079137773/125000000000) (-2629439855067/1000000000000) (1639139/4000000) (682973485247/1000000000000) (-759053906451/1000000000000) (83426082199/250000000000) (29055188777299/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b10 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (21/16) ≤ τ) (h4 : τ ≤ (3/2)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (21/16) (3/2) (3993/4096) (32548920741/500000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (21/16) (3/2) (791/512) (205993117/2000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3993/4096) _ _ _ _ (32548920741/500000000000) cs_10.1 cs_10.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (791/512) _ _ _ _ (205993117/2000000000) cs_11.1 cs_11.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (3/2) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (162059/250000) (761307/1000000) (10801559/16000000) (3433429/4000000) (3788421/3200000) (541203/400000) (14606443/3200000) (18991093/4000000) (-54143367/16000000) (-6429669/2000000) (334977523223/1000000000000) (902735508931/1000000000000) (-73234493169/200000000000) (-746272814551/200000000000) (618856516077/500000000000) (-20487682693/5000000000) (10801559/16000000) (838089867837/1000000000000) (-1182856915497/1000000000000) (4129129873/12500000000) (208858886329839/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b11 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (9/8) ≤ τ) (h4 : τ ≤ (21/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/8) (21/16) (865/1024) (650291123/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (9/8) (21/16) (1371/1024) (103061441813/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (865/1024) _ _ _ _ (650291123/10000000000) cs_8.1 cs_8.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (1371/1024) _ _ _ _ (103061441813/1000000000000) cs_9.1 cs_9.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (21/16) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (183717/250000) (339031/500000) (88263/200000) (4915047/8000000) (4323999/4000000) (10089331/8000000) (4850523/1000000) (40188711/8000000) (-11949489/4000000) (-4491529/1600000) (132153236759/500000000000) (738063894619/1000000000000) (123003349841/200000000000) (-3215267634489/1000000000000) (1002370368137/1000000000000) (-650062721321/250000000000) (88263/200000) (81244596197/125000000000) (-350408438969/500000000000) (195227445819/500000000000) (13711933551811/125000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b12 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (21/16) ≤ τ) (h4 : τ ≤ (3/2)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (21/16) (3/2) (3993/4096) (32548920741/500000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (21/16) (3/2) (791/512) (205993117/2000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3993/4096) _ _ _ _ (32548920741/500000000000) cs_10.1 cs_10.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (791/512) _ _ _ _ (205993117/2000000000) cs_11.1 cs_11.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (3/2) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (658657/1000000) (752309/1000000) (1118789/1600000) (7051737/8000000) (18345651/16000000) (21073931/16000000) (37209481/8000000) (38667273/8000000) (-53876013/16000000) (-51147733/16000000) (86739601253/250000000000) (218577483761/250000000000) (-93194285223/250000000000) (-1856469503379/500000000000) (152658542507/125000000000) (-81714322953/20000000000) (1118789/1600000) (158378908699/200000000000) (-110117790977/100000000000) (15598390349/40000000000) (195962608085069/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b13 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3/4) ≤ τ) (h4 : τ ≤ (9/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/4) (9/8) (1331/2048) (5201678341/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3/4) (9/8) (4219/4096) (4121401613/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1331/2048) _ _ _ _ (5201678341/40000000000) cs_12.1 cs_12.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (4219/4096) _ _ _ _ (4121401613/20000000000) cs_13.1 cs_13.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (3/4) (9/8) (148650889/250000000) (648419779/1000000000) (54836417/125000000) (125816971/250000000) _ _ _ _ _ _ _ _ (421439/500000) (537917/1000000) (174717/2000000) (3155497/8000000) (3066551/4000000) (9199653/8000000) (10289253/2000000) (43613641/8000000) (-9843457/4000000) (-16620363/8000000) (29094788457/500000000000) (4552550799/12500000000) (794133779817/500000000000) (-2616844075449/1000000000000) (211196820417/500000000000) (-205715303163/200000000000) (174717/2000000) (251156760871/1000000000000) (-64706190831/250000000000) (79690497547/1000000000000) (63584882220869/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b14 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (9/8) ≤ τ) (h4 : τ ≤ (21/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 44 (124185781/200000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 44 (93974307/200000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/8) (21/16) (865/1024) (650291123/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (9/8) (21/16) (1371/1024) (103061441813/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (865/1024) _ _ _ _ (650291123/10000000000) cs_8.1 cs_8.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (1371/1024) _ _ _ _ (103061441813/1000000000000) cs_9.1 cs_9.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (11/16) (21/16) (124185781/200000000) (648419779/1000000000) (93974307/200000000) (125816971/250000000) _ _ _ _ _ _ _ _ (371571/500000) (668983/1000000) (3791421/8000000) (10332933/16000000) (16721471/16000000) (490497/400000) (39462237/8000000) (16334913/3200000) (-47500897/16000000) (-5575311/2000000) (17739899401/62500000000) (713547459771/1000000000000) (125089277569/200000000000) (-3195285102427/1000000000000) (997385850187/1000000000000) (-1284919357291/500000000000) (3791421/8000000) (619305703819/1000000000000) (-129331729211/200000000000) (111643670691/250000000000) (104040314303163/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b15 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (21/16) ≤ τ) (h4 : τ ≤ (3/2)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 44 (124185781/200000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 44 (93974307/200000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (21/16) (3/2) (3993/4096) (32548920741/500000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (21/16) (3/2) (791/512) (205993117/2000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3993/4096) _ _ _ _ (32548920741/500000000000) cs_10.1 cs_10.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (791/512) _ _ _ _ (205993117/2000000000) cs_11.1 cs_11.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (11/16) (3/2) (124185781/200000000) (648419779/1000000000) (93974307/200000000) (125816971/250000000) _ _ _ _ _ _ _ _ (83617/125000) (148637/200000) (11593269/16000000) (181147/200000) (17763581/16000000) (10256787/8000000) (606489/128000) (4919351/1000000) (-53582179/16000000) (-25416093/8000000) (35953000263/100000000000) (846569868263/1000000000000) (-189702708109/500000000000) (-18463445177/5000000000) (1206099870893/1000000000000) (-2036047225809/500000000000) (11593269/16000000) (374451136077/500000000000) (-1024677179057/1000000000000) (448804405597/1000000000000) (18465276325567/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b16 (σ τ : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (9/8) ≤ τ) (h4 : τ ≤ (3/2)) : CE3 σ τ := by
  have hp := rpow_encl σ 44 48 (148650889/250000000) (155232227/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 44 48 (54836417/125000000) (234935769/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/8) (3/2) (1863/2048) (2601056049/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (9/8) (3/2) (2953/2048) (824095609/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1863/2048) _ _ _ _ (2601056049/20000000000) cs_14.1 cs_14.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (2953/2048) _ _ _ _ (824095609/4000000000) cs_15.1 cs_15.2 hy.1 hy.2
  exact boxE3_pt σ τ (11/16) (3/4) (3/2) (148650889/250000000) (155232227/250000000) (54836417/125000000) (234935769/500000000) _ _ _ _ _ _ _ _ (715999/1000000) (697957/1000000) (8983231/16000000) (3471743/4000000) (1567981/1600000) (20673761/16000000) (15543827/3200000) (20655719/4000000) (-25662031/8000000) (-46330111/16000000) (271717467917/1000000000000) (80756790111/125000000000) (-100023831691/250000000000) (-960503822783/250000000000) (183554357761/200000000000) (-530263827237/125000000000) (8983231/16000000) (545710369219/1000000000000) (-996623520199/1000000000000) (2763469663/25000000000) (87365804853333/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b17 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (0) ≤ τ) (h4 : τ ≤ (3/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (0) (3/8) (133/1024) (1300473803/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (0) (3/8) (211/1024) (211/1024) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (133/1024) _ _ _ _ (1300473803/10000000000) cs_0.1 cs_0.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (211/1024) _ _ _ _ (211/1024) cs_1.1 cs_1.2 hy.1 hy.2
  exact boxE3_pt σ τ (3/4) (7/8) (3/8) (109050773/200000000) (594603559/1000000000) (76480179/200000000) (438691339/1000000000) _ _ _ _ _ _ _ _ (993533/1000000) (112657/1000000) (-993533/4000000) (-327781/4000000) (112657/8000000) (3205913/8000000) (22851259/4000000) (23517011/4000000) (-5294879/8000000) (-2201623/8000000) (-278592728401/1000000000000) (-212166229/1000000000000) (882962421119/200000000000) (-67948907113/250000000000) (-27880489463/100000000000) (4143016477143/1000000000000) (-993533/4000000) (-82889191307/500000000000) (792146604429/1000000000000) (75596994363/200000000000) (123133048939/40000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b18 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (3/8) ≤ τ) (h4 : τ ≤ (3/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/8) (3/4) (1597/4096) (5198712299/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3/8) (3/4) (2531/4096) (1648314359/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1597/4096) _ _ _ _ (5198712299/40000000000) cs_2.1 cs_2.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (2531/4096) _ _ _ _ (1648314359/8000000000) cs_3.1 cs_3.2 hy.1 hy.2
  exact boxE3_pt σ τ (3/4) (7/8) (3/4) (109050773/200000000) (594603559/1000000000) (76480179/200000000) (438691339/1000000000) _ _ _ _ _ _ _ _ (59023/62500) (65717/200000) (-902981/8000000) (513571/4000000) (3161689/8000000) (3161689/4000000) (44426683/8000000) (23178403/4000000) (-12610391/8000000) (-4724351/4000000) (-119071330649/1000000000000) (98850700023/1000000000000) (845559151639/250000000000) (-247598807609/200000000000) (-10110315313/500000000000) (2144242568511/1000000000000) (-902981/8000000) (-1502907367/125000000000) (409980138647/1000000000000) (285084254711/1000000000000) (7741352928857/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b19 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (0) ≤ τ) (h4 : τ ≤ (3/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (0) (3/4) (1065/4096) (1065/4096) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (0) (3/4) (1687/4096) (3296751859/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1065/4096) _ _ _ _ (1065/4096) cs_16.1 cs_16.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (1687/4096) _ _ _ _ (3296751859/8000000000) cs_17.1 cs_17.2 hy.1 hy.2
  exact boxE3_pt σ τ (7/8) (1) (3/4) (499999999/1000000000) (136313467/250000000) (83333333/250000000) (191200449/500000000) _ _ _ _ _ _ _ _ (244159/250000) (214433/1000000) (-244159/2000000) (643299/4000000) (0) (6074249/8000000) (11475473/2000000) (24082563/4000000) (-643299/500000) (-843707/1600000) (-37429490281/250000000000) (-277116413/125000000000) (1446717856419/500000000000) (-1045249277657/1000000000000) (-37983723107/250000000000) (1848186435181/1000000000000) (-244159/2000000) (-82843087781/1000000000000) (154015535649/500000000000) (103108483517/1000000000000) (3013370031609/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b20 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (3/4) ≤ τ) (h4 : τ ≤ (9/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/4) (9/8) (1331/2048) (5201678341/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3/4) (9/8) (4219/4096) (4121401613/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1331/2048) _ _ _ _ (5201678341/40000000000) cs_12.1 cs_12.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (4219/4096) _ _ _ _ (4121401613/20000000000) cs_13.1 cs_13.2 hy.1 hy.2
  exact boxE3_pt σ τ (3/4) (7/8) (9/8) (109050773/200000000) (594603559/1000000000) (76480179/200000000) (438691339/1000000000) _ _ _ _ _ _ _ _ (853401/1000000) (521061/1000000) (354891/2000000) (959037/2000000) (5641467/8000000) (8722731/8000000) (10595703/2000000) (11199849/2000000) (-19369461/8000000) (-16288197/8000000) (118196610179/1000000000000) (167504568477/500000000000) (102223233227/62500000000) (-1287323631893/500000000000) (453205747133/1000000000000) (-469537766077/500000000000) (354891/2000000) (15444511579/62500000000) (-12873884457/62500000000) (1707621359/7812500000) (58994448181977/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b21 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (9/8) ≤ τ) (h4 : τ ≤ (3/2)) : CE3 σ τ := by
  have hp := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/8) (3/2) (1863/2048) (2601056049/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (9/8) (3/2) (2953/2048) (824095609/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1863/2048) _ _ _ _ (2601056049/20000000000) cs_14.1 cs_14.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (2953/2048) _ _ _ _ (824095609/4000000000) cs_15.1 cs_15.2 hy.1 hy.2
  exact boxE3_pt σ τ (3/4) (7/8) (3/2) (109050773/200000000) (594603559/1000000000) (76480179/200000000) (438691339/1000000000) _ _ _ _ _ _ _ _ (145841/200000) (171037/250000) (2349461/4000000) (7480571/8000000) (7246993/8000000) (2529689/2000000) (19850381/4000000) (42482411/8000000) (-25592111/8000000) (-5680087/2000000) (14212917243/50000000000) (298597440983/500000000000) (-51429503951/125000000000) (-3831547152069/1000000000000) (440726613413/500000000000) (-4242983183677/1000000000000) (2349461/4000000) (480615778743/1000000000000) (-930679987101/1000000000000) (68650520821/500000000000) (91948115694263/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b22 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (3/4) ≤ τ) (h4 : τ ≤ (9/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/4) (9/8) (1331/2048) (5201678341/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3/4) (9/8) (4219/4096) (4121401613/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1331/2048) _ _ _ _ (5201678341/40000000000) cs_12.1 cs_12.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (4219/4096) _ _ _ _ (4121401613/20000000000) cs_13.1 cs_13.2 hy.1 hy.2
  exact boxE3_pt σ τ (7/8) (1) (9/8) (499999999/1000000000) (136313467/250000000) (83333333/250000000) (191200449/500000000) _ _ _ _ _ _ _ _ (863133/1000000) (504777/1000000) (2165529/8000000) (4542993/8000000) (2589399/4000000) (4136487/4000000) (43595913/8000000) (45973377/8000000) (-9525249/4000000) (-7978161/4000000) (45076901613/250000000000) (76883576933/250000000000) (1682385843523/1000000000000) (-1266124869181/500000000000) (60980239273/125000000000) (-849863894839/1000000000000) (2165529/8000000) (60980239151/250000000000) (-162494358283/1000000000000) (352117723321/1000000000000) (13969782928493/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b23 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (9/8) ≤ τ) (h4 : τ ≤ (3/2)) : CE3 σ τ := by
  have hp := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/8) (3/2) (1863/2048) (2601056049/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (9/8) (3/2) (2953/2048) (824095609/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1863/2048) _ _ _ _ (2601056049/20000000000) cs_14.1 cs_14.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (2953/2048) _ _ _ _ (824095609/4000000000) cs_15.1 cs_15.2 hy.1 hy.2
  exact boxE3_pt σ τ (7/8) (1) (3/2) (499999999/1000000000) (136313467/250000000) (83333333/250000000) (191200449/500000000) _ _ _ _ _ _ _ _ (373021/500000) (166437/250000) (524569/800000) (499311/500000) (3357189/4000000) (2404563/2000000) (20527853/4000000) (2737437/500000) (-12620763/4000000) (-5584413/2000000) (317334732743/1000000000000) (69163033847/125000000000) (-1325584153/3125000000) (-3779058986543/1000000000000) (870639003519/1000000000000) (-4203245915503/1000000000000) (524569/800000) (54414937611/125000000000) (-401831253151/500000000000) (143684122293/500000000000) (84119992737251/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b24 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3/2) ≤ τ) (h4 : τ ≤ (27/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/2) (27/16) (4525/4096) (2600622307/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3/2) (27/16) (1793/1024) (2061162601/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4525/4096) _ _ _ _ (2600622307/40000000000) cs_18.1 cs_18.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (1793/1024) _ _ _ _ (2061162601/20000000000) cs_19.1 cs_19.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (27/16) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (281179/500000) (206693/250000) (958979/1000000) (9193169/8000000) (4820999/4000000) (10898921/8000000) (4333127/1000000) (36186353/8000000) (-15021529/4000000) (-5757227/1600000) (368587774313/1000000000000) (499172354099/500000000000) (-1276768351767/1000000000000) (-4081610696079/1000000000000) (1366932482511/1000000000000) (-2679189523923/500000000000) (958979/1000000) (925587946357/1000000000000) (-773415398849/500000000000) (337736148659/1000000000000) (359700861142153/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b25 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/16) ≤ τ) (h4 : τ ≤ (15/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (27/16) (15/8) (5057/4096) (520254587/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (27/16) (15/8) (8015/4096) (41244373/400000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5057/4096) _ _ _ _ (520254587/8000000000) cs_20.1 cs_20.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (8015/4096) _ _ _ _ (41244373/400000000) cs_21.1 cs_21.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (15/8) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (58723/125000) (882667/1000000) (20073737/16000000) (11595761/8000000) (18862837/16000000) (2644357/2000000) (65173001/16000000) (34145393/8000000) (-13174639/3200000) (-7947647/2000000) (166140796677/500000000000) (1036266246409/1000000000000) (-81878657331/40000000000) (-529835012051/125000000000) (1368547839763/1000000000000) (-6285646529683/1000000000000) (20073737/16000000) (463340874807/500000000000) (-907254931831/500000000000) (91695112113/250000000000) (18639339282277/31250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b26 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3/2) ≤ τ) (h4 : τ ≤ (27/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/2) (27/16) (4525/4096) (2600622307/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3/2) (27/16) (1793/1024) (2061162601/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4525/4096) _ _ _ _ (2600622307/40000000000) cs_18.1 cs_18.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (1793/1024) _ _ _ _ (2061162601/20000000000) cs_19.1 cs_19.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (27/16) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (35951/62500) (817879/1000000) (1950323/2000000) (18631437/16000000) (9356229/8000000) (4251197/3200000) (1770583/400000) (73852173/16000000) (-29901963/8000000) (-57260399/16000000) (93701897247/250000000000) (968755823309/1000000000000) (-1302868476351/1000000000000) (-4062441713309/1000000000000) (1343563412297/1000000000000) (-268265509483/50000000000) (1950323/2000000) (871193086843/1000000000000) (-1446052747281/1000000000000) (200150919781/500000000000) (83925247210733/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b27 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (27/16) ≤ τ) (h4 : τ ≤ (15/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (27/16) (15/8) (5057/4096) (520254587/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (27/16) (15/8) (8015/4096) (41244373/400000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5057/4096) _ _ _ _ (520254587/8000000000) cs_20.1 cs_20.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (8015/4096) _ _ _ _ (41244373/400000000) cs_21.1 cs_21.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (15/8) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (30353/62500) (874039/1000000) (20199517/16000000) (11653641/8000000) (1835673/1600000) (20687713/16000000) (2672869/640000) (6992949/1600000) (-32775507/8000000) (-63220031/16000000) (66872727223/200000000000) (504231142257/500000000000) (-1048042694413/500000000000) (-1054487255177/250000000000) (1342825920629/1000000000000) (-3157017204767/500000000000) (20199517/16000000) (870714882661/1000000000000) (-850875949533/500000000000) (86286559219/200000000000) (55406994679211/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b28 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (15/8) ≤ τ) (h4 : τ ≤ (33/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/8) (33/16) (2795/2048) (1017111417/15625000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (15/8) (33/16) (8859/4096) (25761512297/250000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (2795/2048) _ _ _ _ (1017111417/15625000000) cs_22.1 cs_22.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (8859/4096) _ _ _ _ (25761512297/250000000000) cs_23.1 cs_23.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (33/16) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (372603/1000000) (463941/500000) (6213909/4000000) (5602377/3200000) (1104579/1000000) (3943791/3200000) (15156381/4000000) (63781773/16000000) (-4462713/1000000) (-69357717/16000000) (21671018599/100000000000) (63081918131/62500000000) (-164712869559/62500000000) (-832605689781/200000000000) (613010438043/500000000000) (-6798434361849/1000000000000) (6213909/4000000) (830172784249/1000000000000) (-392507792119/200000000000) (210555536827/500000000000) (956292156311181/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b29 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (33/16) ≤ τ) (h4 : τ ≤ (9/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (33/16) (9/4) (3061/2048) (32506423441/500000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (33/16) (9/4) (9703/4096) (103008639757/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3061/2048) _ _ _ _ (32506423441/500000000000) cs_24.1 cs_24.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (9703/4096) _ _ _ _ (103008639757/1000000000000) cs_25.1 cs_25.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (9/4) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (274073/1000000) (240401/250000) (7385087/4000000) (32699233/16000000) (15775637/16000000) (877973/800000) (13962839/4000000) (59010241/16000000) (-76538347/16000000) (-18688631/4000000) (20458258057/1000000000000) (114877172897/125000000000) (-1510366981421/500000000000) (-1916034765717/500000000000) (939475641233/1000000000000) (-1713200873569/250000000000) (7385087/4000000) (159036261949/250000000000) (-395646795453/200000000000) (504182820531/1000000000000) (59514777159653/40000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b30 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (15/8) ≤ τ) (h4 : τ ≤ (33/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/8) (33/16) (2795/2048) (1017111417/15625000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (15/8) (33/16) (8859/4096) (25761512297/250000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (2795/2048) _ _ _ _ (1017111417/15625000000) cs_22.1 cs_22.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (8859/4096) _ _ _ _ (25761512297/250000000000) cs_23.1 cs_23.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (33/16) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (391963/1000000) (14373/15625) (24852419/16000000) (14001999/8000000) (8639061/8000000) (19373883/16000000) (62480867/16000000) (32816223/8000000) (-7102959/1600000) (-68933829/16000000) (216682137757/1000000000000) (493372170511/500000000000) (-1355937034467/500000000000) (-517654220167/125000000000) (1203426478779/1000000000000) (-685310783027/100000000000) (24852419/16000000) (390162763901/500000000000) (-1847042399239/1000000000000) (486559316063/1000000000000) (2211826228769/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b31 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (33/16) ≤ τ) (h4 : τ ≤ (9/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (33/16) (9/4) (3061/2048) (32506423441/500000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (33/16) (9/4) (9703/4096) (103008639757/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3061/2048) _ _ _ _ (32506423441/500000000000) cs_24.1 cs_24.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (9703/4096) _ _ _ _ (103008639757/1000000000000) cs_25.1 cs_25.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (9/4) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (297123/1000000) (477367/500000) (29426361/16000000) (16293843/8000000) (15533463/16000000) (8689783/8000000) (57950169/16000000) (30555747/8000000) (-76121001/16000000) (-37137449/8000000) (5094829003/250000000000) (452454709687/500000000000) (-3128297094157/1000000000000) (-1905587068887/500000000000) (462644367693/500000000000) (-6939471231931/1000000000000) (29426361/16000000) (299987757267/500000000000) (-467579743057/250000000000) (284402052403/500000000000) (1371692556560819/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b32 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (3/2) ≤ τ) (h4 : τ ≤ (27/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 44 (124185781/200000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 44 (93974307/200000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/2) (27/16) (4525/4096) (2600622307/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3/2) (27/16) (1793/1024) (2061162601/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4525/4096) _ _ _ _ (2600622307/40000000000) cs_18.1 cs_18.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (1793/1024) _ _ _ _ (2061162601/20000000000) cs_19.1 cs_19.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (11/16) (27/16) (124185781/200000000) (648419779/1000000000) (93974307/200000000) (125816971/250000000) _ _ _ _ _ _ _ _ (9186/15625) (404403/500000) (198549/200000) (9449121/8000000) (9076863/8000000) (5181561/4000000) (4520169/1000000) (37668513/8000000) (-1189833/320000) (-14229783/4000000) (381565884143/1000000000000) (469914956583/500000000000) (-664531809223/500000000000) (-4041229008169/1000000000000) (1321395797309/1000000000000) (-1074058525323/200000000000) (198549/200000) (410246422747/500000000000) (-1351347903329/1000000000000) (92377988433/200000000000) (15724215542167/50000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b33 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (27/16) ≤ τ) (h4 : τ ≤ (15/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 44 (124185781/200000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 44 (93974307/200000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (27/16) (15/8) (5057/4096) (520254587/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (27/16) (15/8) (8015/4096) (41244373/400000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5057/4096) _ _ _ _ (520254587/8000000000) cs_20.1 cs_20.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (8015/4096) _ _ _ _ (41244373/400000000) cs_21.1 cs_21.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (11/16) (15/8) (124185781/200000000) (648419779/1000000000) (93974307/200000000) (125816971/250000000) _ _ _ _ _ _ _ _ (20049/40000) (865201/1000000) (20353077/16000000) (4689981/3200000) (446477/400000) (5056989/4000000) (68470677/16000000) (14313501/3200000) (-8150027/2000000) (-3141567/800000) (67381104527/200000000000) (245280731047/250000000000) (-429036738421/200000000000) (-4195376554009/1000000000000) (1318028446823/1000000000000) (-3170280123057/500000000000) (20353077/16000000) (204600490061/250000000000) (-1595500169219/1000000000000) (19798764141/40000000000) (258198537884089/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b34 (σ τ : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3/2) ≤ τ) (h4 : τ ≤ (27/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 44 48 (148650889/250000000) (155232227/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 44 48 (54836417/125000000) (234935769/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/2) (27/16) (4525/4096) (2600622307/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3/2) (27/16) (1793/1024) (2061162601/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4525/4096) _ _ _ _ (2600622307/40000000000) cs_18.1 cs_18.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (1793/1024) _ _ _ _ (2061162601/20000000000) cs_19.1 cs_19.2 hy.1 hy.2
  exact boxE3_pt σ τ (11/16) (3/4) (27/16) (148650889/250000000) (155232227/250000000) (54836417/125000000) (234935769/500000000) _ _ _ _ _ _ _ _ (30019/50000) (799589/1000000) (4047059/4000000) (19187383/16000000) (4401869/4000000) (4041641/3200000) (18456179/4000000) (76823863/16000000) (-14788267/4000000) (-56552339/16000000) (38887620827/100000000000) (455775102041/500000000000) (-67764688071/50000000000) (-803645870719/200000000000) (20319162693/15625000000) (-1074704623003/200000000000) (4047059/4000000) (7732381691/10000000000) (-631216392633/500000000000) (261285066917/500000000000) (5913983578903/20000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b35 (σ τ : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (27/16) ≤ τ) (h4 : τ ≤ (15/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 44 48 (148650889/250000000) (155232227/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 44 48 (54836417/125000000) (234935769/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (27/16) (15/8) (5057/4096) (520254587/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (27/16) (15/8) (8015/4096) (41244373/400000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5057/4096) _ _ _ _ (520254587/8000000000) cs_20.1 cs_20.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (8015/4096) _ _ _ _ (41244373/400000000) cs_21.1 cs_21.2 hy.1 hy.2
  exact boxE3_pt σ τ (11/16) (3/4) (15/8) (148650889/250000000) (155232227/250000000) (54836417/125000000) (234935769/500000000) _ _ _ _ _ _ _ _ (20659/40000) (171237/200000) (1026731/800000) (472393/320000) (3473913/3200000) (791007/640000) (3505811/800000) (58561/12800) (-12964839/3200000) (-12483717/3200000) (169955306591/500000000000) (954230475739/1000000000000) (-2194154005253/1000000000000) (-130349408963/31250000000) (1294141088921/1000000000000) (-6365335092069/1000000000000) (1026731/800000) (384750446719/500000000000) (-747722447399/500000000000) (3484185929/6250000000) (482847424926723/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b36 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (15/8) ≤ τ) (h4 : τ ≤ (33/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 44 (124185781/200000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 44 (93974307/200000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/8) (33/16) (2795/2048) (1017111417/15625000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (15/8) (33/16) (8859/4096) (25761512297/250000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (2795/2048) _ _ _ _ (1017111417/15625000000) cs_22.1 cs_22.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (8859/4096) _ _ _ _ (25761512297/250000000000) cs_23.1 cs_23.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (11/16) (33/16) (124185781/200000000) (648419779/1000000000) (93974307/200000000) (125816971/250000000) _ _ _ _ _ _ _ _ (16433/40000) (227901/250000) (2488317/1600000) (28028807/16000000) (1688277/1600000) (19026849/16000000) (6432237/1600000) (67468007/16000000) (-35315607/8000000) (-13697427/3200000) (108475124087/500000000000) (964165998959/1000000000000) (-1393858905289/500000000000) (-4118007270223/1000000000000) (1181116247133/1000000000000) (-6905725080801/1000000000000) (2488317/1600000) (73338921801/100000000000) (-1737714824451/1000000000000) (550872518559/1000000000000) (820904943145041/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b37 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (33/16) ≤ τ) (h4 : τ ≤ (9/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 44 (124185781/200000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 44 (93974307/200000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (33/16) (9/4) (3061/2048) (32506423441/500000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (33/16) (9/4) (9703/4096) (103008639757/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3061/2048) _ _ _ _ (32506423441/500000000000) cs_24.1 cs_24.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (9703/4096) _ _ _ _ (103008639757/1000000000000) cs_25.1 cs_25.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (11/16) (9/4) (124185781/200000000) (648419779/1000000000) (93974307/200000000) (125816971/250000000) _ _ _ _ _ _ _ _ (39927/125000) (947509/1000000) (29351301/16000000) (8128311/4000000) (15278273/16000000) (1718403/1600000) (60015237/16000000) (3158859/800000) (-75682591/16000000) (-36888417/8000000) (1016366649/50000000000) (44502160109/50000000000) (-3234039550907/1000000000000) (-378922412619/100000000000) (22759263379/25000000000) (-7023263677097/1000000000000) (29351301/16000000) (565275379541/1000000000000) (-883645762387/500000000000) (632440167267/1000000000000) (126782759963133/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b38 (σ τ : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (15/8) ≤ τ) (h4 : τ ≤ (9/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 44 48 (148650889/250000000) (155232227/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 44 48 (54836417/125000000) (234935769/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/8) (9/4) (183/128) (65018268469/500000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (15/8) (9/4) (9281/4096) (1648068077/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (183/128) _ _ _ _ (65018268469/500000000000) cs_26.1 cs_26.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (9281/4096) _ _ _ _ (1648068077/8000000000) cs_27.1 cs_27.2 hy.1 hy.2
  exact boxE3_pt σ τ (11/16) (3/4) (9/4) (148650889/250000000) (155232227/250000000) (54836417/125000000) (234935769/500000000) _ _ _ _ _ _ _ _ (385009/1000000) (230701/250000) (1030363/640000) (7920227/4000000) (7620743/8000000) (2309293/2000000) (62719939/16000000) (17160443/4000000) (-36673849/8000000) (-1752871/400000) (853621761/50000000000) (819252801569/1000000000000) (-726272820089/200000000000) (-2232556438459/500000000000) (836325236789/1000000000000) (-8096476977363/1000000000000) (1030363/640000) (497281959767/1000000000000) (-475538011217/250000000000) (205072102399/1000000000000) (293693445580167/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b39 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (9/4) ≤ τ) (h4 : τ ≤ (39/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/4) (39/16) (3327/2048) (1300690689/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (9/4) (39/16) (10547/4096) (8052619/78125000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3327/2048) _ _ _ _ (1300690689/20000000000) cs_28.1 cs_28.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (10547/4096) _ _ _ _ (8052619/78125000) cs_29.1 cs_29.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (39/16) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (35637/200000) (196779/200000) (1699737/800000) (3712461/1600000) (532077/640000) (118563/128000) (102201/32000) (5423037/1600000) (-16230399/3200000) (-15926709/3200000) (-17217150231/62500000000) (776103356409/1000000000000) (-1604510886767/500000000000) (-811361482053/250000000000) (500628952713/1000000000000) (-3227233850873/500000000000) (1699737/800000) (338989767349/1000000000000) (-931622169191/500000000000) (600416678967/1000000000000) (1126824049041871/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b40 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (39/16) ≤ τ) (h4 : τ ≤ (21/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (39/16) (21/8) (7187/4096) (32546209947/500000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (39/16) (21/8) (5695/2048) (824764319/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7187/4096) _ _ _ _ (32546209947/500000000000) cs_30.1 cs_30.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (5695/2048) _ _ _ _ (824764319/8000000000) cs_31.1 cs_31.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (21/8) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (17769/200000) (199189/200000) (7626219/3200000) (1648311/640000) (1043657/1600000) (233981/320000) (9332043/3200000) (9947379/3200000) (-1703483/320000) (-8391167/1600000) (-127693139979/200000000000) (149708685897/250000000000) (-403606892467/125000000000) (-1214123895463/500000000000) (-39630956307/1000000000000) (-2828551465331/500000000000) (7626219/3200000) (-14011659011/500000000000) (-1633064955047/1000000000000) (722105164431/1000000000000) (3332370787294999/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b41 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (9/4) ≤ τ) (h4 : τ ≤ (39/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/4) (39/16) (3327/2048) (1300690689/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (9/4) (39/16) (10547/4096) (8052619/78125000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3327/2048) _ _ _ _ (1300690689/20000000000) cs_28.1 cs_28.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (10547/4096) _ _ _ _ (8052619/78125000) cs_29.1 cs_29.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (39/16) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (51171/250000) (39149/40000) (1056291/500000) (36942171/16000000) (6620487/8000000) (14833751/16000000) (1670343/500000) (11318367/3200000) (-40358313/8000000) (-79123849/16000000) (-274120658169/1000000000000) (154509431733/200000000000) (-3348758836041/1000000000000) (-645606913769/200000000000) (31151656281/62500000000) (-3288396702443/500000000000) (1056291/500000) (80797399951/250000000000) (-354514085309/200000000000) (663201173259/1000000000000) (517839174367199/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b42 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (39/16) ≤ τ) (h4 : τ ≤ (21/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (39/16) (21/8) (7187/4096) (32546209947/500000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (39/16) (21/8) (5695/2048) (824764319/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7187/4096) _ _ _ _ (32546209947/500000000000) cs_30.1 cs_30.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (5695/2048) _ _ _ _ (824764319/8000000000) cs_31.1 cs_31.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (21/8) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (118133/1000000) (15514/15625) (37896013/16000000) (20496417/8000000) (10564563/16000000) (5955929/8000000) (49236781/16000000) (26166801/8000000) (-84753453/16000000) (-41703079/8000000) (-127027088701/200000000000) (151544697521/250000000000) (-3397430012441/1000000000000) (-4832508103/2000000000) (-28956653421/1000000000000) (-5813684063941/1000000000000) (37896013/16000000) (-19607354303/1000000000000) (-1566898001291/1000000000000) (390997728453/500000000000) (190921889816693/62500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b43 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (21/8) ≤ τ) (h4 : τ ≤ (45/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (21/8) (45/16) (7719/4096) (8126267011/125000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (21/8) (45/16) (6117/2048) (103030656563/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7719/4096) _ _ _ _ (8126267011/125000000000) cs_32.1 cs_32.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (6117/2048) _ _ _ _ (103030656563/1000000000000) cs_33.1 cs_33.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (45/16) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (9077/1000000) (499929/500000) (2096071/800000) (44930071/16000000) (92253/200000) (8407329/16000000) (10698203/4000000) (45801463/16000000) (-5537883/1000000) (-87579039/16000000) (-1049157589371/1000000000000) (204381978587/500000000000) (-3123306912887/1000000000000) (-1424286859643/1000000000000) (-640393632197/1000000000000) (-454759377253/100000000000) (2096071/800000) (-452826681117/1000000000000) (-262555449697/200000000000) (427242410199/500000000000) (4821778851136373/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b44 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (45/16) ≤ τ) (h4 : τ ≤ (3)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (45/16) (3) (8251/4096) (2601489821/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (45/16) (3) (6539/2048) (103024032907/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (8251/4096) _ _ _ _ (2601489821/40000000000) cs_34.1 cs_34.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (6539/2048) _ _ _ _ (103024032907/1000000000000) cs_35.1 cs_35.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (3) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (-59417/1000000) (998133/1000000) (708311/250000) (1209643/400000) (826983/3200000) (5311299/16000000) (1238371/500000) (5335211/2000000) (-91685853/16000000) (-90509469/16000000) (-298925993009/200000000000) (54152632337/250000000000) (-1469463274909/500000000000) (-296650379921/1000000000000) (-1278019435697/1000000000000) (-3235576929739/1000000000000) (708311/250000) (-225924052947/250000000000) (-467015304307/500000000000) (497758589799/500000000000) (6841542987441121/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b45 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (21/8) ≤ τ) (h4 : τ ≤ (45/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (21/8) (45/16) (7719/4096) (8126267011/125000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (21/8) (45/16) (6117/2048) (103030656563/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7719/4096) _ _ _ _ (8126267011/125000000000) cs_32.1 cs_32.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (6117/2048) _ _ _ _ (103030656563/1000000000000) cs_33.1 cs_33.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (45/16) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (1257/31250) (99909/100000) (10420053/4000000) (22358853/8000000) (1920987/4000000) (880371/1600000) (11385429/4000000) (4857921/1600000) (-22057173/4000000) (-8710893/1600000) (-522099337759/500000000000) (26599075633/62500000000) (-828181964491/250000000000) (-1418219817247/1000000000000) (-61861346539/100000000000) (-4730947675211/1000000000000) (10420053/4000000) (-83776071881/200000000000) (-255016006201/200000000000) (91105285959/100000000000) (4409957858306443/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b46 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (45/16) ≤ τ) (h4 : τ ≤ (3)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (45/16) (3) (8251/4096) (2601489821/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (45/16) (3) (6539/2048) (103024032907/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (8251/4096) _ _ _ _ (2601489821/40000000000) cs_34.1 cs_34.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (6539/2048) _ _ _ _ (103024032907/1000000000000) cs_35.1 cs_35.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (3) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (-6851/250000) (249881/250000) (11285751/4000000) (2408449/800000) (585219/2000000) (180109/500000) (2125611/800000) (11384549/4000000) (-11409069/2000000) (-2818463/500000) (-148793488851/100000000000) (9810279331/40000000000) (-1567808345059/500000000000) (-147656570459/500000000000) (-248535581047/200000000000) (-857732457759/250000000000) (11285751/4000000) (-420725862507/500000000000) (-924700591861/1000000000000) (1688456693/1600000000) (6244746644473177/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b47 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (9/4) ≤ τ) (h4 : τ ≤ (39/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 44 (124185781/200000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 44 (93974307/200000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/4) (39/16) (3327/2048) (1300690689/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (9/4) (39/16) (10547/4096) (8052619/78125000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3327/2048) _ _ _ _ (1300690689/20000000000) cs_28.1 cs_28.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (10547/4096) _ _ _ _ (8052619/78125000) cs_29.1 cs_29.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (11/16) (39/16) (124185781/200000000) (648419779/1000000000) (93974307/200000000) (125816971/250000000) _ _ _ _ _ _ _ _ (46037/200000) (973043/1000000) (16824219/8000000) (4599719/2000000) (21043/25600) (14815473/16000000) (27873099/8000000) (7361939/2000000) (-80260253/16000000) (-15719331/3200000) (-68262257769/250000000000) (767348660481/1000000000000) (-3485076357979/1000000000000) (-1604891606769/500000000000) (98859925881/200000000000) (-6694859571517/1000000000000) (16824219/8000000) (76731231907/250000000000) (-842326952559/500000000000) (72529839751/100000000000) (477029669379427/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b48 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (39/16) ≤ τ) (h4 : τ ≤ (21/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 44 (124185781/200000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 44 (93974307/200000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (39/16) (21/8) (7187/4096) (32546209947/500000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (39/16) (21/8) (5695/2048) (824764319/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7187/4096) _ _ _ _ (32546209947/500000000000) cs_30.1 cs_30.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (5695/2048) _ _ _ _ (824764319/8000000000) cs_31.1 cs_31.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (11/16) (21/8) (124185781/200000000) (648419779/1000000000) (93974307/200000000) (125816971/250000000) _ _ _ _ _ _ _ _ (7313/50000) (123643/125000) (2356191/1000000) (10203187/4000000) (532493/800000) (1509723/2000000) (3233751/1000000) (13713427/4000000) (-21076991/4000000) (-2072001/400000) (-316172612043/500000000000) (122214600819/200000000000) (-1780516023461/500000000000) (-1201776755861/500000000000) (-21272219991/1000000000000) (-1491146389661/250000000000) (2356191/1000000) (-6896664093/500000000000) (-750446088259/500000000000) (3287130841/3906250000) (701467001944959/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b49 (σ τ : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (9/4) ≤ τ) (h4 : τ ≤ (21/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 44 48 (148650889/250000000) (155232227/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 44 48 (54836417/125000000) (234935769/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/4) (21/8) (865/512) (650291123/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (9/4) (21/8) (10969/4096) (4122017339/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (865/512) _ _ _ _ (650291123/5000000000) cs_36.1 cs_36.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (10969/4096) _ _ _ _ (4122017339/20000000000) cs_37.1 cs_37.2 hy.1 hy.2
  exact boxE3_pt σ τ (11/16) (3/4) (21/8) (148650889/250000000) (155232227/250000000) (54836417/125000000) (234935769/500000000) _ _ _ _ _ _ _ _ (53313/250000) (488447/500000) (8525481/4000000) (2008827/800000) (1448081/2000000) (6920527/8000000) (13643529/4000000) (15162183/4000000) (-10274647/2000000) (-7994077/1600000) (-623833491611/1000000000000) (312390971701/500000000000) (-1042914729619/250000000000) (-671226892131/200000000000) (948451791/1000000000000) (-7527793379131/1000000000000) (8525481/4000000) (563952807/1000000000000) (-552671227/312500000) (363386276407/1000000000000) (2582341862318623/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b50 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (21/8) ≤ τ) (h4 : τ ≤ (3)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (21/8) (3) (7985/4096) (5199146071/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (21/8) (3) (791/256) (205993117/1000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7985/4096) _ _ _ _ (5199146071/40000000000) cs_38.1 cs_38.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (791/256) _ _ _ _ (205993117/1000000000) cs_39.1 cs_39.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (3/4) (3) (148650889/250000000) (648419779/1000000000) (54836417/125000000) (125816971/250000000) _ _ _ _ _ _ _ _ (50383/1000000) (998629/1000000) (1041003/400000) (2386633/800000) (3055301/8000000) (4205079/8000000) (5809611/2000000) (13142357/4000000) (-44878891/8000000) (-43729113/8000000) (-1490633207911/1000000000000) (305216782837/1000000000000) (-989499929213/250000000000) (-1445767735149/1000000000000) (-592708212537/500000000000) (-5403767452001/1000000000000) (1041003/400000) (-76864745637/100000000000) (-1359771305599/1000000000000) (474088738031/1000000000000) (1205036814825537/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b51 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (3/2) ≤ τ) (h4 : τ ≤ (15/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/2) (15/8) (4791/4096) (1039785837/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3/2) (15/8) (3797/2048) (1030427369/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4791/4096) _ _ _ _ (1039785837/8000000000) cs_40.1 cs_40.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (3797/2048) _ _ _ _ (1030427369/5000000000) cs_41.1 cs_41.2 hy.1 hy.2
  exact boxE3_pt σ τ (3/4) (7/8) (15/8) (109050773/200000000) (594603559/1000000000) (76480179/200000000) (438691339/1000000000) _ _ _ _ _ _ _ _ (144787/250000) (815099/1000000) (2155723/2000000) (11647337/8000000) (62119/64000) (5158709/4000000) (9105499/2000000) (39446441/8000000) (-31359877/8000000) (-14403667/4000000) (140378045503/500000000000) (767413821601/1000000000000) (-598504213481/250000000000) (-4571680316191/1000000000000) (1048169912607/1000000000000) (-1393139434023/200000000000) (2155723/2000000) (22860747841/40000000000) (-763947754657/500000000000) (121484686711/1000000000000) (492635832529453/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b52 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (15/8) ≤ τ) (h4 : τ ≤ (9/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/8) (9/4) (183/128) (65018268469/500000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (15/8) (9/4) (9281/4096) (1648068077/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (183/128) _ _ _ _ (65018268469/500000000000) cs_26.1 cs_26.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (9281/4096) _ _ _ _ (1648068077/8000000000) cs_27.1 cs_27.2 hy.1 hy.2
  exact boxE3_pt σ τ (3/4) (7/8) (9/4) (109050773/200000000) (594603559/1000000000) (76480179/200000000) (438691339/1000000000) _ _ _ _ _ _ _ _ (206891/500000) (455133/500000) (6413213/4000000) (7985503/4000000) (1779249/2000000) (72411/62500) (16343981/4000000) (17916271/4000000) (-9143943/2000000) (-215151/50000) (8501016709/500000000000) (765098483409/1000000000000) (-3791306746757/1000000000000) (-4453171810257/1000000000000) (782100516827/1000000000000) (-4122239278507/500000000000) (6413213/4000000) (213221664809/500000000000) (-1808390668767/1000000000000) (221355910851/1000000000000) (1171878155099603/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b53 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (3/2) ≤ τ) (h4 : τ ≤ (15/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/2) (15/8) (4791/4096) (1039785837/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3/2) (15/8) (3797/2048) (1030427369/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4791/4096) _ _ _ _ (1039785837/8000000000) cs_40.1 cs_40.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (3797/2048) _ _ _ _ (1030427369/5000000000) cs_41.1 cs_41.2 hy.1 hy.2
  exact boxE3_pt σ τ (7/8) (1) (15/8) (499999999/1000000000) (136313467/250000000) (83333333/250000000) (191200449/500000000) _ _ _ _ _ _ _ _ (7561/12500) (79619/100000) (44747/40000) (238857/160000) (22683/25000) (986939/800000) (949591/200000) (4097709/800000) (-193491/50000) (-2834773/800000) (291386991841/1000000000000) (717373978193/1000000000000) (-124345621047/50000000000) (-2256587922357/500000000000) (504380485017/500000000000) (-3500044132827/500000000000) (44747/40000) (63047560501/125000000000) (-1338420019433/1000000000000) (11385418583/40000000000) (43811613924291/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b54 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (15/8) ≤ τ) (h4 : τ ≤ (9/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/8) (9/4) (183/128) (65018268469/500000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (15/8) (9/4) (9281/4096) (1648068077/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (183/128) _ _ _ _ (65018268469/500000000000) cs_26.1 cs_26.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (9281/4096) _ _ _ _ (1648068077/8000000000) cs_27.1 cs_27.2 hy.1 hy.2
  exact boxE3_pt σ τ (7/8) (1) (9/4) (499999999/1000000000) (136313467/250000000) (83333333/250000000) (191200449/500000000) _ _ _ _ _ _ _ _ (450013/1000000) (892909/1000000) (6471811/4000000) (8036181/4000000) (1350039/1600000) (8993143/8000000) (17272123/4000000) (18836493/4000000) (-36109437/8000000) (-33866489/8000000) (17157382251/1000000000000) (725666272289/1000000000000) (-498254652127/125000000000) (-4396394611511/1000000000000) (37141182727/50000000000) (-8382431828527/1000000000000) (6471811/4000000) (371411826527/1000000000000) (-1602724729327/1000000000000) (483299809/1250000000) (1019954911939169/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b55 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (9/4) ≤ τ) (h4 : τ ≤ (21/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/4) (21/8) (865/512) (650291123/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (9/4) (21/8) (10969/4096) (4122017339/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (865/512) _ _ _ _ (650291123/5000000000) cs_36.1 cs_36.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (10969/4096) _ _ _ _ (4122017339/20000000000) cs_37.1 cs_37.2 hy.1 hy.2
  exact boxE3_pt σ τ (3/4) (7/8) (21/8) (109050773/200000000) (594603559/1000000000) (76480179/200000000) (438691339/1000000000) _ _ _ _ _ _ _ _ (250221/1000000) (193617/200000) (528909/250000) (5019891/2000000) (5472063/8000000) (7190811/8000000) (1808481/500000) (8022543/2000000) (-40996017/8000000) (-39277269/8000000) (-623563130133/1000000000000) (590237382363/1000000000000) (-68977767447/15625000000) (-669551690697/200000000000) (-3332574777/100000000000) (-7762335570093/1000000000000) (528909/250000) (-19815608231/1000000000000) (-851317346253/500000000000) (393185699263/1000000000000) (1266857489393027/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b56 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (21/8) ≤ τ) (h4 : τ ≤ (3)) : CE3 σ τ := by
  have hp := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (21/8) (3) (7985/4096) (5199146071/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (21/8) (3) (791/256) (205993117/1000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7985/4096) _ _ _ _ (5199146071/40000000000) cs_38.1 cs_38.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (791/256) _ _ _ _ (205993117/1000000000) cs_39.1 cs_39.2 hy.1 hy.2
  exact boxE3_pt σ τ (3/4) (7/8) (3) (109050773/200000000) (594603559/1000000000) (76480179/200000000) (438691339/1000000000) _ _ _ _ _ _ _ _ (106911/1000000) (994167/1000000) (4132737/1600000) (23753097/8000000) (1619649/4000000) (2277099/4000000) (25795413/8000000) (1155393/320000) (-22240359/4000000) (-21582909/4000000) (-1483560948789/1000000000000) (161798807091/500000000000) (-271845570517/62500000000) (-716470321433/500000000000) (-1159963334607/1000000000000) (-2891234885569/500000000000) (4132737/1600000) (-689718327067/1000000000000) (-634179851657/500000000000) (624882594619/1000000000000) (253301621569207/50000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b57 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (9/4) ≤ τ) (h4 : τ ≤ (21/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/4) (21/8) (865/512) (650291123/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (9/4) (21/8) (10969/4096) (4122017339/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (865/512) _ _ _ _ (650291123/5000000000) cs_36.1 cs_36.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (10969/4096) _ _ _ _ (4122017339/20000000000) cs_37.1 cs_37.2 hy.1 hy.2
  exact boxE3_pt σ τ (7/8) (1) (21/8) (499999999/1000000000) (136313467/250000000) (83333333/250000000) (191200449/500000000) _ _ _ _ _ _ _ _ (37041/125000) (954981/1000000) (1689333/800000) (20054601/8000000) (333369/500000) (7177869/8000000) (15558537/4000000) (6855669/1600000) (-1265787/250000) (-38661219/8000000) (-311393956889/500000000000) (17979219713/31250000000) (-943119889991/200000000000) (-3307676746889/1000000000000) (-23726441481/500000000000) (-2005819049211/250000000000) (1689333/800000) (-25873867983/1000000000000) (-191756751411/125000000000) (551738370729/1000000000000) (1084811607632677/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b58 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (21/8) ≤ τ) (h4 : τ ≤ (3)) : CE3 σ τ := by
  have hp := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (21/8) (3) (7985/4096) (5199146071/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (21/8) (3) (791/256) (205993117/1000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7985/4096) _ _ _ _ (5199146071/40000000000) cs_38.1 cs_38.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (791/256) _ _ _ _ (205993117/1000000000) cs_39.1 cs_39.2 hy.1 hy.2
  exact boxE3_pt σ τ (7/8) (1) (3) (499999999/1000000000) (136313467/250000000) (83333333/250000000) (191200449/500000000) _ _ _ _ _ _ _ _ (498/3125) (987119/1000000) (20570139/8000000) (2961357/1000000) (5229/12500) (4811759/8000000) (28219419/8000000) (3917517/1000000) (-2752197/500000) (-42569953/8000000) (-369918381643/250000000000) (334312814603/1000000000000) (-943850858823/200000000000) (-354646697787/250000000000) (-1145360711969/1000000000000) (-6137841085263/1000000000000) (20570139/8000000) (-624512358457/1000000000000) (-1173557971393/1000000000000) (15463940903/20000000000) (535583291689863/125000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b59 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3) ≤ τ) (h4 : τ ≤ (51/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3) (51/16) (549/256) (650897091/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3) (51/16) (6961/2048) (2061778327/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (549/256) _ _ _ _ (650897091/10000000000) cs_42.1 cs_42.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (6961/2048) _ _ _ _ (2061778327/20000000000) cs_43.1 cs_43.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (51/16) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (-116233/1000000) (993121/1000000) (48483439/16000000) (10315807/3200000) (255991/4000000) (295723/2000000) (37325071/16000000) (40420667/16000000) (-23578913/4000000) (-11621729/2000000) (-1959560280073/1000000000000) (49584801119/1000000000000) (-21628312291/8000000000) (54990166427/62500000000) (-954987739477/500000000000) (-1823696373543/1000000000000) (48483439/16000000) (-1350556616533/1000000000000) (-32903487359/62500000000) (1153202523223/1000000000000) (1907282186458089/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b60 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (51/16) ≤ τ) (h4 : τ ≤ (27/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (51/16) (27/8) (2329/1024) (32503712647/500000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (51/16) (27/8) (14765/4096) (412320589/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (2329/1024) _ _ _ _ (32503712647/500000000000) cs_44.1 cs_44.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (14765/4096) _ _ _ _ (412320589/4000000000) cs_45.1 cs_45.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (27/8) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (-161957/1000000) (123337/125000) (10291039/3200000) (1364431/400000) (-919403/8000000) (-366239/16000000) (35907323/16000000) (4878671/2000000) (-48280811/8000000) (-19017811/3200000) (-7589519191/3125000000) (-95102367307/1000000000000) (-243380456853/100000000000) (1021264080543/500000000000) (-2523748508427/1000000000000) (-97819101861/250000000000) (10291039/3200000) (-356911937779/200000000000) (-112951769937/1000000000000) (329609557167/250000000000) (2615914447469627/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b61 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3) ≤ τ) (h4 : τ ≤ (27/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3) (27/8) (4525/2048) (2600622307/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3) (27/8) (14343/4096) (206107491/1000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4525/2048) _ _ _ _ (2600622307/20000000000) cs_46.1 cs_46.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (14343/4096) _ _ _ _ (206107491/1000000000) cs_47.1 cs_47.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (27/8) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (-108721/1000000) (993971/1000000) (24181467/8000000) (54435481/16000000) (23223/4000000) (1739189/16000000) (18962859/8000000) (8799653/3200000) (-23832081/4000000) (-93682027/16000000) (-247056941893/100000000000) (3906423779/1000000000000) (-3140275365559/1000000000000) (214115443/250000000) (-2466662995151/1000000000000) (-2283813593559/1000000000000) (24181467/8000000) (-835123012791/500000000000) (-615531032597/1000000000000) (736906316821/1000000000000) (2974914854925091/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b62 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/8) ≤ τ) (h4 : τ ≤ (15/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (27/8) (15/4) (5057/2048) (520254587/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (27/8) (15/4) (16031/4096) (206001886363/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5057/2048) _ _ _ _ (520254587/4000000000) cs_48.1 cs_48.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (16031/4096) _ _ _ _ (206001886363/1000000000000) cs_49.1 cs_49.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (15/4) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (-13277/62500) (977073/1000000) (27124483/8000000) (15080959/4000000) (-5906409/16000000) (-456843/2000000) (16927747/8000000) (9982591/4000000) (-99705417/16000000) (-12181719/2000000) (-43000582199/12500000000) (-277931022299/1000000000000) (-2301889202067/1000000000000) (748763559937/250000000000) (-3717977598219/1000000000000) (693165037681/1000000000000) (27124483/8000000) (-2629007178743/1000000000000) (4670527733/25000000000) (948374305577/1000000000000) (2356745045352541/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b63 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (27/8) ≤ τ) (h4 : τ ≤ (15/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (27/8) (15/4) (5057/2048) (520254587/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (27/8) (15/4) (16031/4096) (206001886363/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5057/2048) _ _ _ _ (520254587/4000000000) cs_48.1 cs_48.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (16031/4096) _ _ _ _ (206001886363/1000000000000) cs_49.1 cs_49.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (15/4) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (-91583/500000) (49149/50000) (13544979/4000000) (30130481/8000000) (-63651/200000) (-376263/2000000) (1829799/800000) (21338513/8000000) (-1243227/200000) (-12172023/2000000) (-859115275717/250000000000) (-119806044589/500000000000) (-307528455431/125000000000) (2992670335973/1000000000000) (-1838036596023/500000000000) (21297707701/40000000000) (13544979/4000000) (-622292815317/250000000000) (13398065281/100000000000) (515527070771/500000000000) (21387274951820467/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b64 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3) ≤ τ) (h4 : τ ≤ (27/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3) (27/8) (4525/2048) (2600622307/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3) (27/8) (14343/4096) (206107491/1000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4525/2048) _ _ _ _ (2600622307/20000000000) cs_46.1 cs_46.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (14343/4096) _ _ _ _ (206107491/1000000000) cs_47.1 cs_47.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (3/4) (27/8) (148650889/250000000) (648419779/1000000000) (54836417/125000000) (125816971/250000000) _ _ _ _ _ _ _ _ (-63/1000) (997913/1000000) (3009489/1000000) (27132651/8000000) (147413/4000000) (1481739/8000000) (2631489/1000000) (24108651/8000000) (-23802499/4000000) (-9283617/1600000) (-1231422898883/500000000000) (24796867267/1000000000000) (-430174933217/125000000000) (3315346721/3906250000) (-2438048930499/1000000000000) (-64816767629/25000000000) (3009489/1000000) (-790439574353/500000000000) (-81550493731/125000000000) (388102950723/500000000000) (5692135960823347/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b65 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (27/8) ≤ τ) (h4 : τ ≤ (15/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (27/8) (15/4) (5057/2048) (520254587/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (27/8) (15/4) (16031/4096) (206001886363/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5057/2048) _ _ _ _ (520254587/4000000000) cs_48.1 cs_48.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (16031/4096) _ _ _ _ (206001886363/1000000000000) cs_49.1 cs_49.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (3/4) (15/4) (148650889/250000000) (648419779/1000000000) (54836417/125000000) (125816971/250000000) _ _ _ _ _ _ _ _ (-439/3125) (494991/500000) (13505237/4000000) (301209/80000) (-558609/2000000) (-411507/4000000) (10133717/4000000) (1168893/400000) (-12438393/2000000) (-966843/160000) (-171768418223/50000000000) (-210286514781/1000000000000) (-336919314719/125000000000) (2971406607639/1000000000000) (-3645654879241/1000000000000) (276052089887/1000000000000) (13505237/4000000) (-590978682777/250000000000) (60550830059/1000000000000) (1072945348951/1000000000000) (20328063891180683/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b66 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (15/4) ≤ τ) (h4 : τ ≤ (33/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/4) (33/8) (11179/4096) (5199362957/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (15/4) (33/8) (8859/2048) (1648736787/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (11179/4096) _ _ _ _ (5199362957/40000000000) cs_50.1 cs_50.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (8859/2048) _ _ _ _ (1648736787/8000000000) cs_51.1 cs_51.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (33/8) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (-50763/200000) (967149/1000000) (11961129/3200000) (32931177/8000000) (-9981747/16000000) (-1872927/4000000) (7087881/3200000) (20748057/8000000) (-102828051/16000000) (-25084503/4000000) (-4306442376817/1000000000000) (-82777170341/250000000000) (-302522907231/200000000000) (4515613677513/1000000000000) (-4637551058181/1000000000000) (1501499570679/500000000000) (11961129/3200000) (-3279243809749/1000000000000) (809365158913/1000000000000) (4953024069/3906250000) (20200534045699453/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b67 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (15/4) ≤ τ) (h4 : τ ≤ (33/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/4) (33/8) (11179/4096) (5199362957/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (15/4) (33/8) (8859/2048) (1648736787/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (11179/4096) _ _ _ _ (5199362957/40000000000) cs_50.1 cs_50.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (8859/2048) _ _ _ _ (1648736787/8000000000) cs_51.1 cs_51.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (33/8) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (-114007/500000) (194711/200000) (7472673/2000000) (8231341/2000000) (-4603797/8000000) (-1373191/3200000) (947301/400000) (5495173/2000000) (-51334437/8000000) (-20065447/3200000) (-861136441019/200000000000) (-152714465107/500000000000) (-801239225291/500000000000) (4515128669213/1000000000000) (-4611111135309/1000000000000) (2912650218631/1000000000000) (7472673/2000000) (-312231142333/100000000000) (183230412953/250000000000) (673473364241/500000000000) (18295483888283113/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b68 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (33/8) ≤ τ) (h4 : τ ≤ (9/2)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (33/8) (9/2) (3061/1024) (130025693763/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (33/8) (9/2) (9703/2048) (206017279513/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3061/1024) _ _ _ _ (130025693763/1000000000000) cs_52.1 cs_52.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (9703/2048) _ _ _ _ (206017279513/1000000000000) cs_53.1 cs_53.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (9/2) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (-276367/1000000) (240237/250000) (65357137/16000000) (8924899/2000000) (-3292947/4000000) (-5276319/8000000) (7765181/3200000) (1121699/400000) (-26355699/4000000) (-51401823/8000000) (-2495502595529/500000000000) (-57991288199/250000000000) (-126623127443/250000000000) (5099444561891/1000000000000) (-2611485171927/500000000000) (4592952052119/1000000000000) (65357137/16000000) (-923299439387/250000000000) (618943794613/500000000000) (814755447089/500000000000) (13276640049958563/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b69 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (33/8) ≤ τ) (h4 : τ ≤ (9/2)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (33/8) (9/2) (3061/1024) (130025693763/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (33/8) (9/2) (9703/2048) (206017279513/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3061/1024) _ _ _ _ (130025693763/1000000000000) cs_52.1 cs_52.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (9703/2048) _ _ _ _ (206017279513/1000000000000) cs_53.1 cs_53.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (9/2) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (-50837/200000) (241763/250000) (32675271/8000000) (71407039/16000000) (-195297/250000) (-5003423/8000000) (20474391/8000000) (47005279/16000000) (-13167/2000) (-51421919/8000000) (-2495776859261/500000000000) (-220116987953/1000000000000) (-106123932237/200000000000) (510143823511/100000000000) (-208466828259/40000000000) (182832742957/40000000000) (32675271/8000000) (-3528966989509/1000000000000) (1150173089067/1000000000000) (852807487279/500000000000) (30013962304980283/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b70 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (15/4) ≤ τ) (h4 : τ ≤ (33/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/4) (33/8) (11179/4096) (5199362957/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (15/4) (33/8) (8859/2048) (1648736787/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (11179/4096) _ _ _ _ (5199362957/40000000000) cs_50.1 cs_50.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (8859/2048) _ _ _ _ (1648736787/8000000000) cs_51.1 cs_51.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (3/4) (33/8) (148650889/250000000) (648419779/1000000000) (54836417/125000000) (125816971/250000000) _ _ _ _ _ _ _ _ (-94987/500000) (981687/1000000) (14915279/4000000) (32965593/8000000) (-538221/1000000) (-2754159/8000000) (10355903/4000000) (23846841/8000000) (-6428343/1000000) (-9975027/1600000) (-4310942990957/1000000000000) (-142828421191/500000000000) (-1738528014357/1000000000000) (2244581463043/500000000000) (-4596599833339/1000000000000) (2750634911729/1000000000000) (14915279/4000000) (-1490263124043/500000000000) (603339852137/1000000000000) (1351633354051/1000000000000) (34602200728150611/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b71 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (33/8) ≤ τ) (h4 : τ ≤ (9/2)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (33/8) (9/2) (3061/1024) (130025693763/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (33/8) (9/2) (9703/2048) (206017279513/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3061/1024) _ _ _ _ (130025693763/1000000000000) cs_52.1 cs_52.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (9703/2048) _ _ _ _ (206017279513/1000000000000) cs_53.1 cs_53.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (3/4) (9/2) (148650889/250000000) (648419779/1000000000) (54836417/125000000) (125816971/250000000) _ _ _ _ _ _ _ _ (-55281/250000) (975143/1000000) (32621967/8000000) (894213/200000) (-3005089/4000000) (-4371663/8000000) (4401603/1600000) (3144321/1000000) (-26408521/4000000) (-51178527/8000000) (-1000128231123/200000000000) (-26460945509/125000000000) (-70989411367/125000000000) (2538645965881/500000000000) (-5212328719687/1000000000000) (2254688320413/500000000000) (32621967/8000000) (-675955407299/200000000000) (197822446309/200000000000) (33741621401/20000000000) (56536548350738497/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b72 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (3) ≤ τ) (h4 : τ ≤ (27/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3) (27/8) (4525/2048) (2600622307/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3) (27/8) (14343/4096) (206107491/1000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4525/2048) _ _ _ _ (2600622307/20000000000) cs_46.1 cs_46.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (14343/4096) _ _ _ _ (206107491/1000000000) cs_47.1 cs_47.2 hy.1 hy.2
  exact boxE3_pt σ τ (3/4) (7/8) (27/8) (109050773/200000000) (594603559/1000000000) (76480179/200000000) (438691339/1000000000) _ _ _ _ _ _ _ _ (-5317/1000000) (199977/200000) (24002557/8000000) (27007529/8000000) (428163/4000000) (936081/4000000) (23747341/8000000) (26752313/8000000) (-23569077/4000000) (-23061159/4000000) (-2451488404347/1000000000000) (18005706891/250000000000) (-1909385051561/500000000000) (843320826161/1000000000000) (-2379465576783/1000000000000) (-2975449276961/1000000000000) (24002557/8000000) (-707419350237/500000000000) (-652651913719/1000000000000) (932829010807/1000000000000) (379681447315201/40000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b73 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (27/8) ≤ τ) (h4 : τ ≤ (15/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (27/8) (15/4) (5057/2048) (520254587/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (27/8) (15/4) (16031/4096) (206001886363/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5057/2048) _ _ _ _ (520254587/4000000000) cs_48.1 cs_48.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (16031/4096) _ _ _ _ (206001886363/1000000000000) cs_49.1 cs_49.2 hy.1 hy.2
  exact boxE3_pt σ τ (3/4) (7/8) (15/4) (109050773/200000000) (594603559/1000000000) (76480179/200000000) (438691339/1000000000) _ _ _ _ _ _ _ _ (-85849/1000000) (996207/1000000) (13491719/4000000) (7514477/2000000) (-1579263/8000000) (-325509/8000000) (11431343/4000000) (6484289/2000000) (-49397199/8000000) (-9628689/1600000) (-1714091980071/500000000000) (-29725417259/200000000000) (-299042900429/100000000000) (2959192973161/1000000000000) (-3576811046437/1000000000000) (-31236031129/1000000000000) (13491719/4000000) (-1063392289041/500000000000) (-6851488161/1000000000000) (1239293683757/1000000000000) (3367786872339967/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b74 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (3) ≤ τ) (h4 : τ ≤ (27/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3) (27/8) (4525/2048) (2600622307/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (3) (27/8) (14343/4096) (206107491/1000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4525/2048) _ _ _ _ (2600622307/20000000000) cs_46.1 cs_46.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (14343/4096) _ _ _ _ (206107491/1000000000) cs_47.1 cs_47.2 hy.1 hy.2
  exact boxE3_pt σ τ (7/8) (1) (27/8) (499999999/1000000000) (136313467/250000000) (83333333/250000000) (191200449/500000000) _ _ _ _ _ _ _ _ (6101/125000) (249677/250000) (2990023/1000000) (6741279/2000000) (18303/125000) (579131/2000000) (3282871/1000000) (293079/80000) (-91341/15625) (-2281073/400000) (-489527710557/200000000000) (98522016179/1000000000000) (-4183568437813/1000000000000) (834162917351/1000000000000) (-1174558268303/500000000000) (-1674702760231/500000000000) (2990023/1000000) (-80054054873/62500000000) (-160101959849/250000000000) (267187570659/250000000000) (7951886481553751/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b75 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (27/8) ≤ τ) (h4 : τ ≤ (15/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (27/8) (15/4) (5057/2048) (520254587/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (27/8) (15/4) (16031/4096) (206001886363/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5057/2048) _ _ _ _ (520254587/4000000000) cs_48.1 cs_48.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (16031/4096) _ _ _ _ (206001886363/1000000000000) cs_49.1 cs_49.2 hy.1 hy.2
  exact boxE3_pt σ τ (7/8) (1) (15/4) (499999999/1000000000) (136313467/250000000) (83333333/250000000) (191200449/500000000) _ _ _ _ _ _ _ _ (-33811/1000000) (31229/31250) (843183/250000) (30013651/8000000) (-101433/800000) (86431/8000000) (1584933/500000) (28390723/8000000) (-24491037/4000000) (-47881313/8000000) (-5348650519/1562500000) (-95460295367/1000000000000) (-3273313447009/1000000000000) (367885090523/125000000000) (-3518596627527/1000000000000) (-13209308913/40000000000) (843183/250000) (-1918528421091/1000000000000) (-63140644879/1000000000000) (139106293403/100000000000) (3500560285222329/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b76 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (15/4) ≤ τ) (h4 : τ ≤ (33/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/4) (33/8) (11179/4096) (5199362957/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (15/4) (33/8) (8859/2048) (1648736787/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (11179/4096) _ _ _ _ (5199362957/40000000000) cs_50.1 cs_50.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (8859/2048) _ _ _ _ (1648736787/8000000000) cs_51.1 cs_51.2 hy.1 hy.2
  exact boxE3_pt σ τ (3/4) (7/8) (33/8) (109050773/200000000) (594603559/1000000000) (76480179/200000000) (438691339/1000000000) _ _ _ _ _ _ _ _ (-35143/250000) (989969/1000000) (14919821/4000000) (32950121/8000000) (-3648907/8000000) (-1118611/4000000) (11546093/4000000) (5240533/1600000) (-51167419/8000000) (-24877867/4000000) (-4308919702313/1000000000000) (-48415764703/200000000000) (-955138400791/500000000000) (4478415876629/1000000000000) (-1137749631457/250000000000) (2568139075047/1000000000000) (14919821/4000000) (-1353019960231/500000000000) (491029340391/1000000000000) (1514944669929/1000000000000) (28515778193125327/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b77 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (33/8) ≤ τ) (h4 : τ ≤ (9/2)) : CE3 σ τ := by
  have hp := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (33/8) (9/2) (3061/1024) (130025693763/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (33/8) (9/2) (9703/2048) (206017279513/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3061/1024) _ _ _ _ (130025693763/1000000000000) cs_52.1 cs_52.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (9703/2048) _ _ _ _ (206017279513/1000000000000) cs_53.1 cs_53.2 hy.1 hy.2
  exact boxE3_pt σ τ (3/4) (7/8) (9/2) (109050773/200000000) (594603559/1000000000) (76480179/200000000) (438691339/1000000000) _ _ _ _ _ _ _ _ (-11097/62500) (984009/1000000) (32649849/8000000) (8944857/2000000) (-5407863/8000000) (-1945599/4000000) (24127353/8000000) (6814233/2000000) (-10528059/1600000) (-5112363/800000) (-1250541538909/250000000000) (-95236559159/500000000000) (-615380413879/1000000000000) (101436914791/20000000000) (-2596319636977/500000000000) (4456465325671/1000000000000) (32649849/8000000) (-3087561792897/1000000000000) (106509770567/125000000000) (1845747496639/1000000000000) (23200230179938059/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b78 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (15/4) ≤ τ) (h4 : τ ≤ (33/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/4) (33/8) (11179/4096) (5199362957/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (15/4) (33/8) (8859/2048) (1648736787/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (11179/4096) _ _ _ _ (5199362957/40000000000) cs_50.1 cs_50.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (8859/2048) _ _ _ _ (1648736787/8000000000) cs_51.1 cs_51.2 hy.1 hy.2
  exact boxE3_pt σ τ (7/8) (1) (33/8) (499999999/1000000000) (136313467/250000000) (83333333/250000000) (191200449/500000000) _ _ _ _ _ _ _ _ (-23191/250000) (995587/1000000) (2986761/800000) (6589427/1600000) (-765303/2000000) (-1787333/8000000) (12707469/4000000) (28494463/8000000) (-12712347/2000000) (-49575509/8000000) (-4308529220159/1000000000000) (-101544736477/500000000000) (-2077357842893/1000000000000) (892438835683/200000000000) (-4511618693113/1000000000000) (1192418167761/500000000000) (2986761/800000) (-2459977543361/1000000000000) (397472720997/1000000000000) (417736606909/250000000000) (23573061173967373/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b79 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (33/8) ≤ τ) (h4 : τ ≤ (9/2)) : CE3 σ τ := by
  have hp := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (33/8) (9/2) (3061/1024) (130025693763/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (33/8) (9/2) (9703/2048) (206017279513/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3061/1024) _ _ _ _ (130025693763/1000000000000) cs_52.1 cs_52.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (9703/2048) _ _ _ _ (206017279513/1000000000000) cs_53.1 cs_53.2 hy.1 hy.2
  exact boxE3_pt σ τ (7/8) (1) (9/2) (499999999/1000000000) (136313467/250000000) (83333333/250000000) (191200449/500000000) _ _ _ _ _ _ _ _ (-26941/200000) (15481/15625) (510873/125000) (35802929/8000000) (-242469/400000) (-3454481/8000000) (1639377/500000) (29337089/8000000) (-13101753/2000000) (-51012113/8000000) (-1001090345639/200000000000) (-170802501933/1000000000000) (-331172084423/500000000000) (5060782420663/1000000000000) (-323515889383/62500000000) (4398438251817/1000000000000) (510873/125000) (-2822372640729/1000000000000) (733073039037/1000000000000) (499421099577/250000000000) (9544397179139193/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b80 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (9/2) ≤ τ) (h4 : τ ≤ (75/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/2) (75/16) (6521/2048) (52036303/800000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (9/2) (75/16) (20671/4096) (103114245313/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (6521/2048) _ _ _ _ (52036303/800000000) cs_54.1 cs_54.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (20671/4096) _ _ _ _ (103114245313/1000000000000) cs_55.1 cs_55.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (75/16) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (-5743/20000) (957781/1000000) (35485141/8000000) (2965231/640000) (-14831783/16000000) (-1626569/2000000) (21701941/8000000) (74503/25600) (-106778759/16000000) (-13119941/2000000) (-493035835643/100000000000) (-20921017201/1000000000000) (305100400633/500000000000) (2760254228353/500000000000) (-4951279373631/1000000000000) (1532677314493/250000000000) (35485141/8000000) (-3501083229623/1000000000000) (413085572061/250000000000) (2586901683621/1000000000000) (41954865172460941/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b81 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (75/16) ≤ τ) (h4 : τ ≤ (39/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (75/16) (39/8) (13575/4096) (65081576719/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (75/16) (39/8) (21515/4096) (51524681/500000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (13575/4096) _ _ _ _ (65081576719/1000000000000) cs_56.1 cs_56.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (21515/4096) _ _ _ _ (51524681/500000000) cs_57.1 cs_57.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (39/8) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (-18343/62500) (477929/500000) (36871883/8000000) (19226207/4000000) (-8100529/8000000) (-224449/250000) (22784459/8000000) (2436499/800000) (-53981713/8000000) (-414559/62500) (-5047938438793/1000000000000) (23943932901/250000000000) (29288057949/25000000000) (8007358767/1600000000) (-4952162707189/1000000000000) (1235224309467/200000000000) (36871883/8000000) (-3501707840773/1000000000000) (1664581760541/1000000000000) (173241205923/62500000000) (21033877209913431/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b82 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (9/2) ≤ τ) (h4 : τ ≤ (39/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/2) (39/8) (3327/1024) (1300690689/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (9/2) (39/8) (21093/4096) (824306823/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3327/1024) _ _ _ _ (1300690689/10000000000) cs_58.1 cs_58.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (21093/4096) _ _ _ _ (824306823/4000000000) cs_59.1 cs_59.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (39/8) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (-33923/125000) (962367/1000000) (8864841/2000000) (38482157/8000000) (-2463/2560) (-12803079/16000000) (5608233/2000000) (1018229/320000) (-53890491/8000000) (-105190311/16000000) (-540820506811/100000000000) (-5366031/244140625) (609587959429/1000000000000) (4600987262097/1000000000000) (-2715092165543/500000000000) (2605287610763/500000000000) (8864841/2000000) (-3676928633949/1000000000000) (40973674227/31250000000) (413329888263/200000000000) (18995962603412943/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b83 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (39/8) ≤ τ) (h4 : τ ≤ (81/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (39/8) (81/16) (14107/4096) (64999292913/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (39/8) (81/16) (22359/4096) (103005328913/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (14107/4096) _ _ _ _ (64999292913/1000000000000) cs_60.1 cs_60.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (22359/4096) _ _ _ _ (103005328913/1000000000000) cs_61.1 cs_61.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (81/16) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (-150117/500000) (5961/6250) (38247459/8000000) (4978527/1000000) (-8821317/8000000) (-3947043/4000000) (23836227/8000000) (3177123/1000000) (-54601797/8000000) (-26837283/4000000) (-5076077622819/1000000000000) (57455973/250000000) (1716086428463/1000000000000) (1058672828283/250000000000) (-4846253730819/1000000000000) (1190155548319/200000000000) (38247459/8000000) (-1713409442601/500000000000) (400961833967/250000000000) (1478980412833/500000000000) (130778566833128177/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b84 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (81/16) ≤ τ) (h4 : τ ≤ (21/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (81/16) (21/4) (14639/4096) (2601923593/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (81/16) (21/4) (23203/4096) (103070212357/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (14639/4096) _ _ _ _ (2601923593/40000000000) cs_62.1 cs_62.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (23203/4096) _ _ _ _ (103070212357/1000000000000) cs_63.1 cs_63.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (21/4) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (-308161/1000000) (951229/1000000) (19801669/4000000) (20592131/4000000) (-19226921/16000000) (-17351209/16000000) (2481161/800000) (13196267/4000000) (-22108981/3200000) (-108669193/16000000) (-31307063381/6250000000) (191940456541/500000000000) (2207434237001/1000000000000) (404668656087/125000000000) (-2312624613939/500000000000) (5444783485697/1000000000000) (19801669/4000000) (-3270545102099/1000000000000) (91717018631/62500000000) (3147344445997/1000000000000) (2522307832600177/15625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b85 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (39/8) ≤ τ) (h4 : τ ≤ (21/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (39/8) (21/4) (14373/4096) (5199579843/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (39/8) (21/4) (22781/4096) (206032672663/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (14373/4096) _ _ _ _ (5199579843/40000000000) cs_64.1 cs_64.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (22781/4096) _ _ _ _ (206032672663/1000000000000) cs_65.1 cs_65.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (21/4) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (-287539/1000000) (29927/31250) (38211513/8000000) (82456549/16000000) (-4601823/4000000) (-7862197/8000000) (24409641/8000000) (10970561/3200000) (-27585759/4000000) (-53830069/8000000) (-1095888094397/200000000000) (14080605047/62500000000) (1662410620623/1000000000000) (3057661424547/1000000000000) (-5254150791233/1000000000000) (472007204517/100000000000) (38211513/8000000) (-3557731434783/1000000000000) (118773032817/100000000000) (2406438018387/1000000000000) (145635894715845207/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b86 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (9/2) ≤ τ) (h4 : τ ≤ (39/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/2) (39/8) (3327/1024) (1300690689/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (9/2) (39/8) (21093/4096) (824306823/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3327/1024) _ _ _ _ (1300690689/10000000000) cs_58.1 cs_58.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (21093/4096) _ _ _ _ (824306823/4000000000) cs_59.1 cs_59.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (3/4) (39/8) (148650889/250000000) (648419779/1000000000) (54836417/125000000) (125816971/250000000) _ _ _ _ _ _ _ _ (-242829/1000000) (484983/500000) (17702217/4000000) (38557161/8000000) (-7530399/8000000) (-2915973/4000000) (11874321/4000000) (26901369/8000000) (-54088767/8000000) (-26195157/4000000) (-5418745979653/1000000000000) (-21503872667/1000000000000) (645340797003/1000000000000) (4583067871551/1000000000000) (-34001561577/6250000000) (2614204334277/500000000000) (17702217/4000000) (-3527565606947/1000000000000) (57341439599/50000000000) (2044817435033/1000000000000) (22291334976122977/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b87 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (39/8) ≤ τ) (h4 : τ ≤ (21/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (39/8) (21/4) (14373/4096) (5199579843/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (39/8) (21/4) (22781/4096) (206032672663/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (14373/4096) _ _ _ _ (5199579843/40000000000) cs_64.1 cs_64.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (22781/4096) _ _ _ _ (206032672663/1000000000000) cs_65.1 cs_65.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (3/4) (21/4) (148650889/250000000) (648419779/1000000000) (54836417/125000000) (125816971/250000000) _ _ _ _ _ _ _ _ (-131211/500000) (964849/1000000) (7630791/1600000) (10327731/2000000) (-4546013/4000000) (-7339911/8000000) (25557699/8000000) (7178667/2000000) (-27702389/4000000) (-53652663/8000000) (-2745212498533/500000000000) (210323680001/1000000000000) (348119747081/200000000000) (3047584389671/1000000000000) (-1056020263413/200000000000) (1197045781269/250000000000) (7630791/1600000) (-3423722129109/1000000000000) (262566806519/250000000000) (2395789471967/1000000000000) (27271751983473397/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b88 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (21/4) ≤ τ) (h4 : τ ≤ (87/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (21/4) (87/16) (3793/1024) (2603154637/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (21/4) (87/16) (12023/2048) (6443678293/62500000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3793/1024) _ _ _ _ (2603154637/40000000000) cs_66.1 cs_66.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (12023/2048) _ _ _ _ (6443678293/62500000000) cs_67.1 cs_67.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (87/16) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (-63573/200000) (94803/100000) (3274383/640000) (8502153/1600000) (-4203609/3200000) (-955821/800000) (10268907/3200000) (5450649/1600000) (-4481157/640000) (-1101273/160000) (-1210226552117/250000000000) (559431523521/1000000000000) (1304456851971/500000000000) (1025129588693/500000000000) (-4281474684947/1000000000000) (291198305083/62500000000) (3274383/640000) (-3027459790969/1000000000000) (627867678609/500000000000) (3344499003749/1000000000000) (197886999805460033/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b89 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (87/16) ≤ τ) (h4 : τ ≤ (45/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (87/16) (45/8) (1963/512) (64996582119/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (87/16) (45/8) (12445/2048) (164854351/1600000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1963/512) _ _ _ _ (64996582119/1000000000000) cs_68.1 cs_68.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (12445/2048) _ _ _ _ (164854351/1600000000) cs_69.1 cs_69.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (45/8) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (-164861/500000) (235993/250000) (42216809/8000000) (10949407/2000000) (-2883397/2000000) (-10567019/8000000) (26390153/8000000) (6992743/2000000) (-14211061/2000000) (-2235107/320000) (-4569833707/1000000000) (757368912853/1000000000000) (1444391435079/500000000000) (356310110537/500000000000) (-3812464794147/1000000000000) (112543846601/31250000000) (42216809/8000000) (-2695819715891/1000000000000) (970646359867/1000000000000) (221995485561/62500000000) (120506212178896821/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b90 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (21/4) ≤ τ) (h4 : τ ≤ (45/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (21/4) (45/8) (7719/2048) (5200810887/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (21/4) (45/8) (6117/1024) (329698101/1600000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7719/2048) _ _ _ _ (5200810887/40000000000) cs_70.1 cs_70.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (6117/1024) _ _ _ _ (329698101/1600000000) cs_71.1 cs_71.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (45/8) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (-9637/31250) (951157/1000000) (20436873/4000000) (43881409/8000000) (-11023809/8000000) (-19246157/16000000) (13035657/4000000) (29078977/8000000) (-11335869/1600000) (-110557229/16000000) (-1288395628793/250000000000) (274896604569/500000000000) (1216240851487/500000000000) (681106823403/1000000000000) (-2301894653017/500000000000) (3113588526377/1000000000000) (20436873/4000000) (-779338402341/250000000000) (783484549987/1000000000000) (2775349190623/1000000000000) (10862429175807987/50000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b91 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (45/8) ≤ τ) (h4 : τ ≤ (93/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (45/8) (93/16) (4059/1024) (650508009/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (45/8) (93/16) (12867/2048) (103020722063/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4059/1024) _ _ _ _ (650508009/10000000000) cs_72.1 cs_72.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (12867/2048) _ _ _ _ (103020722063/1000000000000) cs_73.1 cs_73.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (93/16) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (-171921/500000) (938921/1000000) (10863723/2000000) (90070389/16000000) (-25404859/16000000) (-5858603/4000000) (6737619/2000000) (57061557/16000000) (-4621651/640000) (-28392707/4000000) (-2098660568141/500000000000) (977866278471/1000000000000) (604350387951/200000000000) (-740552494393/1000000000000) (-3219454857811/1000000000000) (1140599722681/500000000000) (10863723/2000000) (-2276498367521/1000000000000) (614826466707/1000000000000) (1885094799593/500000000000) (36468984416381877/125000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b92 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (93/16) ≤ τ) (h4 : τ ≤ (6)) : CE3 σ τ := by
  have hp := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (93/16) (6) (16769/4096) (16269038783/250000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (93/16) (6) (13289/2048) (103085605507/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (16769/4096) _ _ _ _ (16269038783/250000000000) cs_74.1 cs_74.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (13289/2048) _ _ _ _ (103085605507/1000000000000) cs_75.1 cs_75.2 hy.1 hy.2
  exact boxE3_pt σ τ (1/2) (9/16) (6) (169281943/250000000) (707106783/1000000000) (539037889/1000000000) (577350271/1000000000) _ _ _ _ _ _ _ _ (-90007/250000) (466417/500000) (44636879/8000000) (2888509/500000) (-560657/320000) (-6504983/4000000) (5471107/1600000) (72337/20000) (-58792457/8000000) (-28892999/4000000) (-931261544611/250000000000) (121925116749/100000000000) (187183706951/62500000000) (-1128907805113/500000000000) (-1252897505477/500000000000) (73712370099/100000000000) (44636879/8000000) (-885932324527/500000000000) (3104200029/15625000000) (2003207013901/500000000000) (351151595464066787/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b93 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (45/8) ≤ τ) (h4 : τ ≤ (93/16)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (45/8) (93/16) (4059/1024) (650508009/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (45/8) (93/16) (12867/2048) (103020722063/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4059/1024) _ _ _ _ (650508009/10000000000) cs_72.1 cs_72.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (12867/2048) _ _ _ _ (103020722063/1000000000000) cs_73.1 cs_73.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (93/16) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (-164417/500000) (944281/1000000) (43479147/8000000) (90119971/16000000) (-6228969/4000000) (-22985093/16000000) (5539023/1600000) (58551907/16000000) (-28891713/4000000) (-113636069/16000000) (-4199631680057/1000000000000) (959117188527/1000000000000) (621048529703/200000000000) (-370358214057/500000000000) (-324051449153/100000000000) (2364526220401/1000000000000) (43479147/8000000) (-438848473501/200000000000) (118999010051/200000000000) (15342584231/4000000000) (65721707429081683/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b94 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (93/16) ≤ τ) (h4 : τ ≤ (6)) : CE3 σ τ := by
  have hp := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (93/16) (6) (16769/4096) (16269038783/250000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (93/16) (6) (13289/2048) (103085605507/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (16769/4096) _ _ _ _ (16269038783/250000000000) cs_74.1 cs_74.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (13289/2048) _ _ _ _ (103085605507/1000000000000) cs_75.1 cs_75.2 hy.1 hy.2
  exact boxE3_pt σ τ (9/16) (5/8) (6) (10131559/15625000) (27085111/40000000) (503267881/1000000000) (134759473/250000000) _ _ _ _ _ _ _ _ (-344673/1000000) (117327/125000) (44679663/8000000) (92519847/16000000) (-1716057/1000000) (-25484277/16000000) (28135359/8000000) (59431239/16000000) (-7347753/1000000) (-115591413/16000000) (-3728574829799/1000000000000) (1194151256233/1000000000000) (385039502537/125000000000) (-2257414950151/1000000000000) (-1267211786783/500000000000) (164580214029/200000000000) (44679663/8000000) (-1716128595277/1000000000000) (103534919461/500000000000) (815179823729/200000000000) (39537680986732739/125000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b95 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (21/4) ≤ τ) (h4 : τ ≤ (45/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (21/4) (45/8) (7719/2048) (5200810887/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (21/4) (45/8) (6117/1024) (329698101/1600000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7719/2048) _ _ _ _ (5200810887/40000000000) cs_70.1 cs_70.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (6117/1024) _ _ _ _ (329698101/1600000000) cs_71.1 cs_71.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (3/4) (45/8) (148650889/250000000) (648419779/1000000000) (54836417/125000000) (125816971/250000000) _ _ _ _ _ _ _ _ (-57029/200000) (47919/50000) (163289/32000) (8796507/1600000) (-2182953/1600000) (-182019/160000) (2713529/800000) (1211823/320000) (-11383401/1600000) (-5510319/800000) (-645682387241/125000000000) (259981278689/500000000000) (2531751810817/1000000000000) (339472678899/500000000000) (-92909930811/20000000000) (642139433723/200000000000) (163289/32000) (-3012231840169/1000000000000) (140850503039/200000000000) (1397400962513/500000000000) (101482985277604991/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b96 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (45/8) ≤ τ) (h4 : τ ≤ (6)) : CE3 σ τ := by
  have hp := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (45/8) (6) (8251/2048) (2601489821/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (45/8) (6) (6539/1024) (206048065813/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (8251/2048) _ _ _ _ (2601489821/20000000000) cs_76.1 cs_76.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (6539/1024) _ _ _ _ (206048065813/1000000000000) cs_77.1 cs_77.2 hy.1 hy.2
  exact boxE3_pt σ τ (5/8) (3/4) (6) (148650889/250000000) (648419779/1000000000) (54836417/125000000) (125816971/250000000) _ _ _ _ _ _ _ _ (-39169/125000) (237383/250000) (10838911/2000000) (5814699/1000000) (-1642729/1000000) (-2813061/2000000) (7078687/2000000) (3934587/1000000) (-7339921/1000000) (-2841489/400000) (-4428751671441/1000000000000) (907552108023/1000000000000) (558294301857/200000000000) (-2263820342567/1000000000000) (-1760599781709/500000000000) (263825583359/500000000000) (10838911/2000000) (-2283215442727/1000000000000) (57868998817/500000000000) (3251978054907/1000000000000) (147484789988838669/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b97 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (9/2) ≤ τ) (h4 : τ ≤ (39/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/2) (39/8) (3327/1024) (1300690689/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (9/2) (39/8) (21093/4096) (824306823/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3327/1024) _ _ _ _ (1300690689/10000000000) cs_58.1 cs_58.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (21093/4096) _ _ _ _ (824306823/4000000000) cs_59.1 cs_59.2 hy.1 hy.2
  exact boxE3_pt σ τ (3/4) (7/8) (39/8) (109050773/200000000) (594603559/1000000000) (76480179/200000000) (438691339/1000000000) _ _ _ _ _ _ _ _ (-204619/1000000) (978739/1000000) (35439223/8000000) (38580059/8000000) (-3500701/4000000) (-2704403/4000000) (25617511/8000000) (28758347/8000000) (-26990437/4000000) (-26194139/4000000) (-5421964018591/1000000000000) (-2499158031/125000000000) (696125065423/1000000000000) (4582889763701/1000000000000) (-5441957282839/1000000000000) (1319753707281/250000000000) (35439223/8000000) (-3235807168303/1000000000000) (1009349997687/1000000000000) (34428839131/15625000000) (72935871084858463/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b98 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (39/8) ≤ τ) (h4 : τ ≤ (21/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (39/8) (21/4) (14373/4096) (5199579843/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (39/8) (21/4) (22781/4096) (206032672663/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (14373/4096) _ _ _ _ (5199579843/40000000000) cs_64.1 cs_64.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (22781/4096) _ _ _ _ (206032672663/1000000000000) cs_65.1 cs_65.2 hy.1 hy.2
  exact boxE3_pt σ τ (3/4) (7/8) (21/4) (109050773/200000000) (594603559/1000000000) (76480179/200000000) (438691339/1000000000) _ _ _ _ _ _ _ _ (-228329/1000000) (973481/1000000) (4774261/1000000) (2067143/400000) (-8616337/8000000) (-6957869/8000000) (3404287/1000000) (7595767/2000000) (-2213737/320000) (-53684957/8000000) (-109893388971/20000000000) (199376342989/1000000000000) (1854782825999/1000000000000) (1524709378483/500000000000) (-5295293105561/1000000000000) (980840316593/200000000000) (4774261/1000000) (-629720025303/200000000000) (937685537293/1000000000000) (1281673205389/500000000000) (111235211936080577/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b99 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (9/2) ≤ τ) (h4 : τ ≤ (39/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/2) (39/8) (3327/1024) (1300690689/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (9/2) (39/8) (21093/4096) (824306823/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3327/1024) _ _ _ _ (1300690689/10000000000) cs_58.1 cs_58.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (21093/4096) _ _ _ _ (824306823/4000000000) cs_59.1 cs_59.2 hy.1 hy.2
  exact boxE3_pt σ τ (7/8) (1) (39/8) (499999999/1000000000) (136313467/250000000) (83333333/250000000) (191200449/500000000) _ _ _ _ _ _ _ _ (-166437/1000000) (19719/20000) (177471/40000) (38618487/8000000) (-6491043/8000000) (-2502891/4000000) (3438153/1000000) (30629511/8000000) (-53816643/8000000) (-26165691/4000000) (-5427364612543/1000000000000) (-18535878663/1000000000000) (747421396891/1000000000000) (4577912541583/1000000000000) (-2722950245603/500000000000) (2662666969237/500000000000) (177471/40000) (-1484699153787/500000000000) (443777826431/500000000000) (294366543161/125000000000) (59781834848306037/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b100 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (39/8) ≤ τ) (h4 : τ ≤ (21/4)) : CE3 σ τ := by
  have hp := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (39/8) (21/4) (14373/4096) (5199579843/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (39/8) (21/4) (22781/4096) (206032672663/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (14373/4096) _ _ _ _ (5199579843/40000000000) cs_64.1 cs_64.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (22781/4096) _ _ _ _ (206032672663/1000000000000) cs_65.1 cs_65.2 hy.1 hy.2
  exact boxE3_pt σ τ (7/8) (1) (21/4) (499999999/1000000000) (136313467/250000000) (83333333/250000000) (191200449/500000000) _ _ _ _ _ _ _ _ (-193767/1000000) (196189/200000) (7651371/1600000) (41393457/8000000) (-4069107/4000000) (-205499/250000) (28956039/8000000) (32092641/8000000) (-27611787/4000000) (-3353833/500000) (-5501394038723/1000000000000) (5888532697/31250000000) (493010392541/250000000000) (1524038289971/500000000000) (-5312960992419/1000000000000) (2510059075053/500000000000) (7651371/1600000) (-57938250633/20000000000) (209171588751/250000000000) (1360940349177/500000000000) (90888757041443827/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b101 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (21/4) ≤ τ) (h4 : τ ≤ (45/8)) : CE3 σ τ := by
  have hp := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (21/4) (45/8) (7719/2048) (5200810887/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (21/4) (45/8) (6117/1024) (329698101/1600000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7719/2048) _ _ _ _ (5200810887/40000000000) cs_70.1 cs_70.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (6117/1024) _ _ _ _ (329698101/1600000000) cs_71.1 cs_71.2 hy.1 hy.2
  exact boxE3_pt σ τ (3/4) (7/8) (45/8) (109050773/200000000) (594603559/1000000000) (76480179/200000000) (438691339/1000000000) _ _ _ _ _ _ _ _ (-15833/62500) (967277/1000000) (20439481/4000000) (44034121/8000000) (-10432483/8000000) (-4352611/4000000) (14359609/4000000) (31874377/8000000) (-56861779/8000000) (-27567259/4000000) (-5171517533919/1000000000000) (497353517343/1000000000000) (2679534000807/1000000000000) (339665680431/500000000000) (-73033812759/15625000000) (3358865361669/1000000000000) (20439481/4000000) (-1389637279803/500000000000) (642216560243/1000000000000) (2972812250637/1000000000000) (165196467353734517/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b102 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (45/8) ≤ τ) (h4 : τ ≤ (6)) : CE3 σ τ := by
  have hp := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (45/8) (6) (8251/2048) (2601489821/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (45/8) (6) (6539/1024) (206048065813/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (8251/2048) _ _ _ _ (2601489821/20000000000) cs_76.1 cs_76.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (6539/1024) _ _ _ _ (206048065813/1000000000000) cs_77.1 cs_77.2 hy.1 hy.2
  exact boxE3_pt σ τ (3/4) (7/8) (6) (109050773/200000000) (594603559/1000000000) (76480179/200000000) (438691339/1000000000) _ _ _ _ _ _ _ _ (-281661/1000000) (959409/1000000) (21727533/4000000) (23307477/4000000) (-12560319/8000000) (-10755927/8000000) (14967669/4000000) (16547613/4000000) (-58611951/8000000) (-56807559/8000000) (-277376319589/62500000000) (86752155593/100000000000) (2951240927443/1000000000000) (-2259679072011/1000000000000) (-1785249778747/500000000000) (86445231929/125000000000) (21727533/4000000) (-1061515872147/500000000000) (16528367029/125000000000) (1720539220969/500000000000) (239626033899444601/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx4_b103 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (21/4) ≤ τ) (h4 : τ ≤ (6)) : CE3 σ τ := by
  have hp := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hr := rpow3_encl σ 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (21/4) (6) (7985/2048) (5199146071/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hy := phase_bound3 τ (21/4) (6) (791/128) (205993117/500000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7985/2048) _ _ _ _ (5199146071/20000000000) cs_78.1 cs_78.2 hx.1 hx.2
  have hdt := trig_shift (τ * Real.log 3) (791/128) _ _ _ _ (205993117/500000000) cs_79.1 cs_79.2 hy.1 hy.2
  exact boxE3_pt σ τ (7/8) (1) (6) (499999999/1000000000) (136313467/250000000) (83333333/250000000) (191200449/500000000) _ _ _ _ _ _ _ _ (-234881/1000000) (971921/1000000) (20410341/4000000) (46887089/8000000) (-704643/500000) (-8893081/8000000) (14773197/4000000) (35612801/8000000) (-1810203/250000) (-55545289/8000000) (-1445628659093/250000000000) (474699858289/1000000000000) (2151947480119/1000000000000) (-223504690003/100000000000) (-5307814778083/1000000000000) (-83099419911/1000000000000) (20410341/4000000) (-1447053269189/500000000000) (-15888646399/1000000000000) (2192590065223/1000000000000) (194863494602938097/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp (by norm_num) hr (by norm_num) hcs.1 hcs.2 hdt.1 hdt.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 8000000 in
theorem rcx4 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ 1) (h3 : 0 ≤ τ) (h4 : τ ≤ (6)) : CE3 σ τ := by
  rcases le_total τ (3) with hh | hh
  · 
    rcases le_total τ (3/2) with hh | hh
    · 
      rcases le_total σ (3/4) with hh | hh
      · 
        rcases le_total τ (3/4) with hh | hh
        · 
          rcases le_total σ (5/8) with hh | hh
          · 
            rcases le_total τ (3/8) with hh | hh
            · 
              exact rcx4_b0 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                exact rcx4_b1 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact rcx4_b2 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (3/8) with hh | hh
            · 
              exact rcx4_b3 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b4 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (5/8) with hh | hh
          · 
            rcases le_total τ (9/8) with hh | hh
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                rcases le_total τ (15/16) with hh | hh
                · 
                  exact rcx4_b5 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b6 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                rcases le_total τ (15/16) with hh | hh
                · 
                  exact rcx4_b7 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b8 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                rcases le_total τ (21/16) with hh | hh
                · 
                  exact rcx4_b9 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b10 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                rcases le_total τ (21/16) with hh | hh
                · 
                  exact rcx4_b11 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b12 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (9/8) with hh | hh
            · 
              exact rcx4_b13 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (11/16) with hh | hh
              · 
                rcases le_total τ (21/16) with hh | hh
                · 
                  exact rcx4_b14 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b15 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact rcx4_b16 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        rcases le_total τ (3/4) with hh | hh
        · 
          rcases le_total σ (7/8) with hh | hh
          · 
            rcases le_total τ (3/8) with hh | hh
            · 
              exact rcx4_b17 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b18 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact rcx4_b19 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (7/8) with hh | hh
          · 
            rcases le_total τ (9/8) with hh | hh
            · 
              exact rcx4_b20 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b21 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (9/8) with hh | hh
            · 
              exact rcx4_b22 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b23 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
    · 
      rcases le_total σ (3/4) with hh | hh
      · 
        rcases le_total τ (9/4) with hh | hh
        · 
          rcases le_total σ (5/8) with hh | hh
          · 
            rcases le_total τ (15/8) with hh | hh
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                rcases le_total τ (27/16) with hh | hh
                · 
                  exact rcx4_b24 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b25 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                rcases le_total τ (27/16) with hh | hh
                · 
                  exact rcx4_b26 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b27 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                rcases le_total τ (33/16) with hh | hh
                · 
                  exact rcx4_b28 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b29 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                rcases le_total τ (33/16) with hh | hh
                · 
                  exact rcx4_b30 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b31 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (15/8) with hh | hh
            · 
              rcases le_total σ (11/16) with hh | hh
              · 
                rcases le_total τ (27/16) with hh | hh
                · 
                  exact rcx4_b32 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b33 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                rcases le_total τ (27/16) with hh | hh
                · 
                  exact rcx4_b34 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b35 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (11/16) with hh | hh
              · 
                rcases le_total τ (33/16) with hh | hh
                · 
                  exact rcx4_b36 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b37 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact rcx4_b38 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (5/8) with hh | hh
          · 
            rcases le_total τ (21/8) with hh | hh
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                rcases le_total τ (39/16) with hh | hh
                · 
                  exact rcx4_b39 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b40 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                rcases le_total τ (39/16) with hh | hh
                · 
                  exact rcx4_b41 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b42 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                rcases le_total τ (45/16) with hh | hh
                · 
                  exact rcx4_b43 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b44 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                rcases le_total τ (45/16) with hh | hh
                · 
                  exact rcx4_b45 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b46 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (21/8) with hh | hh
            · 
              rcases le_total σ (11/16) with hh | hh
              · 
                rcases le_total τ (39/16) with hh | hh
                · 
                  exact rcx4_b47 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b48 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact rcx4_b49 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b50 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        rcases le_total τ (9/4) with hh | hh
        · 
          rcases le_total σ (7/8) with hh | hh
          · 
            rcases le_total τ (15/8) with hh | hh
            · 
              exact rcx4_b51 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b52 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (15/8) with hh | hh
            · 
              exact rcx4_b53 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b54 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (7/8) with hh | hh
          · 
            rcases le_total τ (21/8) with hh | hh
            · 
              exact rcx4_b55 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b56 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (21/8) with hh | hh
            · 
              exact rcx4_b57 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b58 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
  · 
    rcases le_total τ (9/2) with hh | hh
    · 
      rcases le_total σ (3/4) with hh | hh
      · 
        rcases le_total τ (15/4) with hh | hh
        · 
          rcases le_total σ (5/8) with hh | hh
          · 
            rcases le_total τ (27/8) with hh | hh
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                rcases le_total τ (51/16) with hh | hh
                · 
                  exact rcx4_b59 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b60 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact rcx4_b61 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                exact rcx4_b62 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact rcx4_b63 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (27/8) with hh | hh
            · 
              exact rcx4_b64 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b65 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (5/8) with hh | hh
          · 
            rcases le_total τ (33/8) with hh | hh
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                exact rcx4_b66 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact rcx4_b67 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                exact rcx4_b68 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact rcx4_b69 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (33/8) with hh | hh
            · 
              exact rcx4_b70 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b71 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        rcases le_total τ (15/4) with hh | hh
        · 
          rcases le_total σ (7/8) with hh | hh
          · 
            rcases le_total τ (27/8) with hh | hh
            · 
              exact rcx4_b72 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b73 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (27/8) with hh | hh
            · 
              exact rcx4_b74 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b75 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (7/8) with hh | hh
          · 
            rcases le_total τ (33/8) with hh | hh
            · 
              exact rcx4_b76 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b77 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (33/8) with hh | hh
            · 
              exact rcx4_b78 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b79 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
    · 
      rcases le_total σ (3/4) with hh | hh
      · 
        rcases le_total τ (21/4) with hh | hh
        · 
          rcases le_total σ (5/8) with hh | hh
          · 
            rcases le_total τ (39/8) with hh | hh
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                rcases le_total τ (75/16) with hh | hh
                · 
                  exact rcx4_b80 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b81 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact rcx4_b82 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                rcases le_total τ (81/16) with hh | hh
                · 
                  exact rcx4_b83 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b84 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact rcx4_b85 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (39/8) with hh | hh
            · 
              exact rcx4_b86 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b87 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (5/8) with hh | hh
          · 
            rcases le_total τ (45/8) with hh | hh
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                rcases le_total τ (87/16) with hh | hh
                · 
                  exact rcx4_b88 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b89 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact rcx4_b90 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                rcases le_total τ (93/16) with hh | hh
                · 
                  exact rcx4_b91 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b92 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                rcases le_total τ (93/16) with hh | hh
                · 
                  exact rcx4_b93 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx4_b94 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (45/8) with hh | hh
            · 
              exact rcx4_b95 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b96 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        rcases le_total τ (21/4) with hh | hh
        · 
          rcases le_total σ (7/8) with hh | hh
          · 
            rcases le_total τ (39/8) with hh | hh
            · 
              exact rcx4_b97 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b98 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (39/8) with hh | hh
            · 
              exact rcx4_b99 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b100 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (7/8) with hh | hh
          · 
            rcases le_total τ (45/8) with hh | hh
            · 
              exact rcx4_b101 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx4_b102 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact rcx4_b103 σ τ (by linarith) (by linarith) (by linarith) (by linarith)


theorem rc_full_shot_4 : ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 0 < s.im → s.im ≤ (6) → riemannZeta s ≠ 0 := by
  intro s h1 h2 h3 h4
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  exact zeta_ne_zero_E3 s (by linarith) hs1 (rcx4 s.re s.im h1.le h2.le h3.le h4)

end EM

#print axioms EM.rc_full_shot_4
