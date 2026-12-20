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

namespace RB_T080_c7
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

theorem pt0 : ((8806080899/10000000000) ≤ Real.cos (1011/2048) ∧ Real.cos (1011/2048) ≤ (88060809/100000000)) ∧ ((4738453249/10000000000) ≤ Real.sin (1011/2048) ∧ Real.sin (1011/2048) ≤ (18953813/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((7090016267/10000000000) ≤ Real.cos (1603/2048) ∧ Real.cos (1603/2048) ≤ (1772504067/2500000000)) ∧ ((3526034221/5000000000) ≤ Real.sin (1603/2048) ∧ Real.sin (1603/2048) ≤ (7052068443/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((2752668291/5000000000) ≤ Real.cos (2023/2048) ∧ Real.cos (2023/2048) ≤ (5505336583/10000000000)) ∧ ((8348129677/10000000000) ≤ Real.sin (2023/2048) ∧ Real.sin (2023/2048) ≤ (4174064839/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((514617307/1250000000) ≤ Real.cos (587/512) ∧ Real.cos (587/512) ≤ (4116938457/10000000000)) ∧ ((4556611069/5000000000) ≤ Real.sin (587/512) ∧ Real.sin (587/512) ≤ (9113222139/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((2897262979/10000000000) ≤ Real.cos (2615/2048) ∧ Real.cos (2615/2048) ≤ (144863149/500000000)) ∧ ((9571095403/10000000000) ≤ Real.sin (2615/2048) ∧ Real.sin (2615/2048) ≤ (2392773851/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((4360715801/5000000000) ≤ Real.cos (1047/2048) ∧ Real.cos (1047/2048) ≤ (8721431603/10000000000)) ∧ ((2446253809/5000000000) ≤ Real.sin (1047/2048) ∧ Real.sin (1047/2048) ≤ (4892507619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt16 : ((689455993/1000000000) ≤ Real.cos (1659/2048) ∧ Real.cos (1659/2048) ≤ (6894559931/10000000000)) ∧ ((3621637867/5000000000) ≤ Real.sin (1659/2048) ∧ Real.sin (1659/2048) ≤ (1448655147/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt17 : ((5212673839/10000000000) ≤ Real.cos (1047/1024) ∧ Real.cos (1047/1024) ≤ (65158423/125000000)) ∧ ((266685441/312500000) ≤ Real.sin (1047/1024) ∧ Real.sin (1047/1024) ≤ (8533934113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt18 : ((1872162181/5000000000) ≤ Real.cos (2431/2048) ∧ Real.cos (2431/2048) ≤ (3744324363/10000000000)) ∧ ((1854508399/2000000000) ≤ Real.sin (2431/2048) ∧ Real.sin (2431/2048) ≤ (2318135499/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt19 : ((1234632557/5000000000) ≤ Real.cos (1353/1024) ∧ Real.cos (1353/1024) ≤ (493853023/2000000000)) ∧ ((1211292761/1250000000) ≤ Real.sin (1353/1024) ∧ Real.sin (1353/1024) ≤ (9690342089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt20 : ((1353212949/10000000000) ≤ Real.cos (2939/2048) ∧ Real.cos (2939/2048) ≤ (27064259/200000000)) ∧ ((4954008849/5000000000) ≤ Real.sin (2939/2048) ∧ Real.sin (2939/2048) ≤ (9908017699/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp21 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt29 : ((863654991/1000000000) ≤ Real.cos (541/1024) ∧ Real.cos (541/1024) ≤ (8636549911/10000000000)) ∧ ((157526057/312500000) ≤ Real.sin (541/1024) ∧ Real.sin (541/1024) ≤ (201633353/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp30 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt32 : ((6690320713/10000000000) ≤ Real.cos (429/512) ∧ Real.cos (429/512) ≤ (3345160357/5000000000)) ∧ ((7432335349/10000000000) ≤ Real.sin (429/512) ∧ Real.sin (429/512) ≤ (148646707/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp33 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt35 : ((2456873389/5000000000) ≤ Real.cos (2165/2048) ∧ Real.cos (2165/2048) ≤ (4913746779/10000000000)) ∧ ((272171341/312500000) ≤ Real.sin (2165/2048) ∧ Real.sin (2165/2048) ≤ (8709482913/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp36 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt38 : ((3370158751/10000000000) ≤ Real.cos (2513/2048) ∧ Real.cos (2513/2048) ≤ (105317461/312500000)) ∧ ((9414989643/10000000000) ≤ Real.sin (2513/2048) ∧ Real.sin (2513/2048) ≤ (2353747411/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp39 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt47 : ((4273305897/5000000000) ≤ Real.cos (559/1024) ∧ Real.cos (559/1024) ≤ (1709322359/2000000000)) ∧ ((1038372319/2000000000) ≤ Real.sin (559/1024) ∧ Real.sin (559/1024) ≤ (1297965399/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((6484617161/10000000000) ≤ Real.cos (443/512) ∧ Real.cos (443/512) ≤ (3242308581/5000000000)) ∧ ((7612472677/10000000000) ≤ Real.sin (443/512) ∧ Real.sin (443/512) ≤ (3806236339/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((4608914633/10000000000) ≤ Real.cos (559/512) ∧ Real.cos (559/512) ≤ (2304457317/5000000000)) ∧ ((887456511/1000000000) ≤ Real.sin (559/512) ∧ Real.sin (559/512) ≤ (8874565111/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((1492965683/5000000000) ≤ Real.cos (649/512) ∧ Real.cos (649/512) ≤ (2985931367/10000000000)) ∧ ((9543804999/10000000000) ≤ Real.sin (649/512) ∧ Real.sin (649/512) ≤ (1908761/2000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (7/10) ≤ t) (h4 : t ≤ (29/40)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/10) ≤ t ∧ t ≤ (29/40) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (508321/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (526943/1048576) := imul_nn (508321/1048576) (526943/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1011/2048) (9311/1048576) (by norm_num) hx2
  have hc2 : (1095457233/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4424078381/5000000000) := cos_encl2 _ (1011/2048) (isub (1095457233/1250000000) (4424078381/5000000000) (imul_nn (4402866863/5000000000) (88060809/100000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-21037931/5000000000) (21037931/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (233003571/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4816648269/10000000000) := sin_encl2 _ (1011/2048) (iadd (233003571/500000000) (4816648269/10000000000) (imul_nn (4738266439/10000000000) (18953813/40000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-78195019/10000000000) (78195019/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (121281101/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6256593123/10000000000) := imul_nn (121281101/200000000) (6256593123/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (806139687/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3405885457/10000000000) := imul_nn (806139687/2500000000) (3405885457/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (321281101/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16256593123/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (806139687/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3405885457/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (806287/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (835185/1048576) := imul_nn (806287/1048576) (835185/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1603/2048) (14449/1048576) (by norm_num) hx3
  have hc3 : (349608409/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3593595617/5000000000) := cos_encl2 _ (1603/2048) (isub (349608409/500000000) (3593595617/5000000000) (imul_nn (3544671573/5000000000) (1772504067/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-48587483/5000000000) (48587483/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6953701049/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7149766317/10000000000) := sin_encl2 _ (1603/2048) (iadd (6953701049/10000000000) (7149766317/10000000000) (imul_nn (7051398923/10000000000) (7052068443/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-48848937/5000000000) (48848937/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (39006869/100000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (829905601/2000000000) := imul_nn (39006869/100000000) (829905601/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (969806857/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4127920713/10000000000) := imul_nn (969806857/2500000000) (4127920713/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (399294839/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2550765141/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (110996659/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (753380617/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (127193/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (131751/131072) := imul_nn (127193/131072) (131751/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2023/2048) (2279/131072) (by norm_num) hx4
  have hc4 : (5359352203/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5650488771/10000000000) := cos_encl2 _ (2023/2048) (isub (5359352203/10000000000) (5650488771/10000000000) (imul_nn (5504504391/10000000000) (5505336583/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-36288047/2500000000) (36288047/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2062786083/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4221926557/5000000000) := sin_encl2 _ (2023/2048) (iadd (2062786083/2500000000) (4221926557/5000000000) (imul_nn (1043358471/1250000000) (4174064839/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-23930859/2500000000) (23930859/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1283032907/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (141262253/500000000) := imul_nn (1283032907/5000000000) (141262253/500000000) hp4 hc4 (by norm_num)
  have hi4 : (3950660191/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1055481891/2500000000) := imul_nn (3950660191/10000000000) (1055481891/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (5632701941/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5807841547/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11054446367/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5877866867/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (295207/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (305881/262144) := imul_nn (295207/262144) (305881/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (587/512) (5337/262144) (by norm_num) hx5
  have hc5 : (491318599/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (860494981/2000000000) := cos_encl2 _ (587/512) (isub (491318599/1250000000) (860494981/2000000000) (imul_nn (102902131/250000000) (4116938457/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-2899007/156250000) (2899007/156250000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4513758277/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9197039051/10000000000) := sin_encl2 _ (587/512) (iadd (4513758277/5000000000) (9197039051/10000000000) (imul_nn (4555666733/5000000000) (9113222139/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-5238557/625000000) (5238557/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (835786223/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1924126019/10000000000) := imul_nn (835786223/5000000000) (1924126019/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (767839237/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2056521249/5000000000) := imul_nn (767839237/2000000000) (2056521249/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (2420238021/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (25155492207/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1861705319/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1983597029/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1315157/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1362603/1048576) := imul_nn (1315157/1048576) (1362603/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2615/2048) (23723/1048576) (by norm_num) hx6
  have hc6 : (334998111/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1556899797/5000000000) := cos_encl2 _ (2615/2048) (isub (334998111/1250000000) (1556899797/5000000000) (imul_nn (1448260751/5000000000) (144863149/500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-108268307/5000000000) (108268307/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1900619643/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1204580391/1250000000) := sin_encl2 _ (2615/2048) (iadd (1900619643/2000000000) (1204580391/1250000000) (imul_nn (9568645939/10000000000) (2392773851/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-16386931/2500000000) (16386931/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (103452107/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1271203779/10000000000) := imul_nn (103452107/1000000000) (1271203779/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (917090557/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (6294631/16000000) := imul_nn (917090557/2500000000) (6294631/16000000) hp6 hs6 (by norm_num)
  have hS6 : (157730633/62500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13213347993/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (928100239/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (19802920607/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-13213347993/10000000000) (-473191899/400000000) hM hS6 (by norm_num)
  have e2 := imul_nn (6496701673/5000000000) (14357117441/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (310356321/500000000) (3813611337/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (5987181773/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (126931783/125000000) := iadd (5987181773/10000000000) (126931783/125000000) (iadd (-219944647/10000000000) (1263659983/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1104114431/625000000) (1915935459/1000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-618841269/625000000) (-435046987/500000000) hM hI6 (by norm_num)
  have f3 := icmul (2751271671/1250000000) (18883893/8000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (1380952193/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (3525320763/5000000000) := isub (1380952193/5000000000) (3525320763/5000000000) (isub (6591692659/2500000000) (14530407447/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5987181773/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1380952193/5000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (17/32) (29/40) (856159/2097152) (5987181773/10000000000) (1380952193/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (29/40) ≤ t) (h4 : t ≤ (3/4)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (29/40) ≤ t ∧ t ≤ (3/4) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (263471/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (272593/524288) := imul_nn (263471/524288) (272593/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1047/2048) (4561/524288) (by norm_num) hx2
  have hc2 : (4339269809/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (273874799/312500000) := cos_encl2 _ (1047/2048) (isub (4339269809/5000000000) (273874799/312500000) (imul_nn (8721101583/10000000000) (8721431603/10000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-8512393/2000000000) (8512393/2000000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4816451113/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4968378991/10000000000) := sin_encl2 _ (1047/2048) (iadd (4816451113/10000000000) (4968378991/10000000000) (imul_nn (978464497/2000000000) (4892507619/10000000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-18967843/2500000000) (18967843/2500000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (375322317/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (774635093/1250000000) := imul_nn (375322317/625000000) (774635093/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (133310657/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (702635061/2000000000) := imul_nn (133310657/400000000) (702635061/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1000322317/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2024635093/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (133310657/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (702635061/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (52177/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (53999/65536) := imul_nn (52177/65536) (53999/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1659/2048) (911/65536) (by norm_num) hx3
  have hc3 : (6793206793/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3497623473/5000000000) := cos_encl2 _ (1659/2048) (isub (6793206793/10000000000) (3497623473/5000000000) (imul_nn (430868363/625000000) (6894559931/10000000000) pt16.1 hd3.1 (by norm_num)) (imul_px (-20137403/2000000000) (20137403/2000000000) pt16.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7146736319/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7339115337/10000000000) := sin_encl2 _ (1659/2048) (iadd (7146736319/10000000000) (7339115337/10000000000) (imul_nn (7242575921/10000000000) (1448655147/2000000000) pt16.2 hd3.1 (by norm_num)) (imul_px (-47919801/5000000000) (47919801/5000000000) pt16.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3789693277/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2019354443/5000000000) := imul_nn (3789693277/10000000000) (2019354443/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3986915077/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1059310363/2500000000) := imul_nn (3986915077/10000000000) (1059310363/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (19794850349/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2023578963/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3659840751/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7750416757/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1053885/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1090371/1048576) := imul_nn (1053885/1048576) (1090371/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1047/1024) (18243/1048576) (by norm_num) hx4
  have hc4 : (5063412569/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5361146207/10000000000) := cos_encl2 _ (1047/1024) (isub (5063412569/10000000000) (5361146207/10000000000) (imul_nn (651485617/1250000000) (65158423/125000000) pt17.1 hd4.1 (by norm_num)) (imul_px (-148472367/10000000000) (148472367/10000000000) pt17.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4220976541/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (862462359/1000000000) := sin_encl2 _ (1047/1024) (iadd (4220976541/5000000000) (862462359/1000000000) (imul_nn (8532642559/10000000000) (8533934113/10000000000) pt17.2 hd4.1 (by norm_num)) (imul_px (-90689477/10000000000) (90689477/10000000000) pt17.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (606092369/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2680573743/10000000000) := imul_nn (606092369/2500000000) (2680573743/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (505252463/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (539039103/1250000000) := imul_nn (505252463/1250000000) (539039103/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (888768793/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22916363373/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5680850603/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12062729581/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1223523/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1265821/1048576) := imul_nn (1223523/1048576) (1265821/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2431/2048) (21149/1048576) (by norm_num) hx5
  have hc5 : (142261699/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (245709041/625000000) := cos_encl2 _ (2431/2048) (isub (142261699/400000000) (245709041/625000000) (imul_nn (233972673/625000000) (3744324363/10000000000) pt18.1 hd5.1 (by norm_num)) (imul_px (-187020293/10000000000) (187020293/10000000000) pt18.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9195135719/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9348062241/10000000000) := sin_encl2 _ (2431/2048) (iadd (9195135719/10000000000) (9348062241/10000000000) (imul_nn (2317663991/2500000000) (2318135499/2500000000) pt18.2 hd5.1 (by norm_num)) (imul_px (-15104049/2000000000) (15104049/2000000000) pt18.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1512516119/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1758151461/10000000000) := imul_nn (1512516119/10000000000) (1758151461/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (195524039/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1045145537/2500000000) := imul_nn (195524039/500000000) (1045145537/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (2966466993/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (12337257417/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7636090993/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16243311729/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1361847/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1409097/1048576) := imul_nn (1361847/1048576) (1409097/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1353/1024) (23625/1048576) (by norm_num) hx6
  have hc6 : (2250309589/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (671898477/2500000000) := cos_encl2 _ (1353/1024) (isub (2250309589/10000000000) (671898477/2500000000) (imul_nn (1234319191/5000000000) (493853023/2000000000) pt19.1 hd6.1 (by norm_num)) (imul_px (-218328793/10000000000) (218328793/10000000000) pt19.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9632248637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1949195201/2000000000) := sin_encl2 _ (1353/1024) (iadd (9632248637/10000000000) (1949195201/2000000000) (imul_nn (9687882553/10000000000) (9690342089/10000000000) pt19.2 hd6.1 (by norm_num)) (imul_px (-13908479/2500000000) (13908479/2500000000) pt19.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (217164721/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1097205979/10000000000) := imul_nn (217164721/2500000000) (1097205979/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3718216551/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (79575587/200000000) := imul_nn (3718216551/10000000000) (79575587/200000000) hp6 hs6 (by norm_num)
  have hS6 : (6150098707/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (25771720813/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (18990398537/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (20222091079/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp21 rp22 h1 h2
  have hx7 : (1479209/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1530327/1048576) := imul_nn (1479209/1048576) (1530327/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2939/2048) (25559/1048576) (by norm_num) hx7
  have hc7 : (277825849/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (199340063/1250000000) := cos_encl2 _ (2939/2048) (isub (277825849/2500000000) (199340063/1250000000) (imul_nn (27056219/200000000) (27064259/200000000) pt20.1 hd7.1 (by norm_num)) (imul_px (-120753777/5000000000) (120753777/5000000000) pt20.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4936044907/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4970501107/5000000000) := sin_encl2 _ (2939/2048) (iadd (4936044907/5000000000) (4970501107/5000000000) (imul_nn (9905074329/10000000000) (9908017699/10000000000) pt20.2 hd7.1 (by norm_num)) (imul_px (-6596903/2000000000) (6596903/2000000000) pt20.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (197626009/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (602747923/10000000000) := imul_nn (197626009/5000000000) (602747923/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1755579727/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3757347083/10000000000) := imul_nn (1755579727/5000000000) (3757347083/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12497823423/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (206050537/78125000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (22501557991/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (11989719081/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-206050537/156250000) (-11716709459/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (16313629543/10000000000) (8992289311/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (1383382063/5000000000) (4219235461/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (5893159301/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (655444039/625000000) := iadd (5893159301/10000000000) (655444039/625000000) (iadd (125055807/400000000) (6267869163/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18121843963/10000000000) (618151611/312500000) hT hS7 (by norm_num)
  have f2 := imul_py (-11989719081/10000000000) (-2636901327/2500000000) hM hI7 (by norm_num)
  have f3 := icmul (12289058089/5000000000) (26301429581/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (236801969/1000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (1438490891/2000000000) := isub (236801969/1000000000) (1438490891/2000000000) (isub (28669449271/10000000000) (31770570633/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5893159301/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (236801969/1000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (1/2) (17/32) (3/4) (3170597/8388608) (5893159301/10000000000) (236801969/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (7/10) ≤ t) (h4 : t ≤ (29/40)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/10) ≤ t ∧ t ≤ (29/40) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp23 rp24 h1 h2
  have hx2 : (508321/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (526943/1048576) := imul_nn (508321/1048576) (526943/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1011/2048) (9311/1048576) (by norm_num) hx2
  have hc2 : (1095457233/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4424078381/5000000000) := cos_encl2 _ (1011/2048) (isub (1095457233/1250000000) (4424078381/5000000000) (imul_nn (4402866863/5000000000) (88060809/100000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-21037931/5000000000) (21037931/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (233003571/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4816648269/10000000000) := sin_encl2 _ (1011/2048) (iadd (233003571/500000000) (4816648269/10000000000) (imul_nn (4738266439/10000000000) (18953813/40000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-78195019/10000000000) (78195019/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2967057307/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1224505421/2000000000) := imul_nn (2967057307/5000000000) (1224505421/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (126218519/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (666580857/2000000000) := imul_nn (126218519/400000000) (666580857/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7967057307/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3224505421/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (126218519/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (666580857/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp25 rp26 h1 h2
  have hx3 : (806287/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (835185/1048576) := imul_nn (806287/1048576) (835185/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1603/2048) (14449/1048576) (by norm_num) hx3
  have hc3 : (349608409/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3593595617/5000000000) := cos_encl2 _ (1603/2048) (isub (349608409/500000000) (3593595617/5000000000) (imul_nn (3544671573/5000000000) (1772504067/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-48587483/5000000000) (48587483/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6953701049/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7149766317/10000000000) := sin_encl2 _ (1603/2048) (iadd (6953701049/10000000000) (7149766317/10000000000) (imul_nn (7051398923/10000000000) (7052068443/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-48848937/5000000000) (48848937/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3769042701/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4009485607/10000000000) := imul_nn (3769042701/10000000000) (4009485607/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (749661493/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3988607539/10000000000) := imul_nn (749661493/2000000000) (3988607539/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3940631463/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2516501589/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (172594261/250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (457594489/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp27 rp28 h1 h2
  have hx4 : (127193/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (131751/131072) := imul_nn (127193/131072) (131751/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2023/2048) (2279/131072) (by norm_num) hx4
  have hc4 : (5359352203/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5650488771/10000000000) := cos_encl2 _ (2023/2048) (isub (5359352203/10000000000) (5650488771/10000000000) (imul_nn (5504504391/10000000000) (5505336583/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-36288047/2500000000) (36288047/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2062786083/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4221926557/5000000000) := sin_encl2 _ (2023/2048) (iadd (2062786083/2500000000) (4221926557/5000000000) (imul_nn (1043358471/1250000000) (4174064839/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-23930859/2500000000) (23930859/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (614318259/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2705464121/10000000000) := imul_nn (614318259/2500000000) (2705464121/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (75663303/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (101073299/250000000) := imul_nn (75663303/200000000) (101073299/250000000) hp4 hs4 (by norm_num)
  have hS4 : (22160430351/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22837476833/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1068693559/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1420555473/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-5352533633/5000000000) (-4847594139/5000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (7480854913/10000000000) (514951359/625000000) hT hI4 (by norm_num)
  have e3 := icmul (614318259/625000000) (2705464121/2500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (6604879791/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (187317799/200000000) := iadd (6604879791/10000000000) (187317799/200000000) (iadd (-3224212353/10000000000) (-727983267/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3102460249/2000000000) (1034823169/625000000) hT hS4 (by norm_num)
  have f2 := imul_py (-332942689/625000000) (-58444179/125000000) hM hI4 (by norm_num)
  have f3 := icmul (75663303/50000000) (101073299/62500000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (160644309/400000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (843949141/1250000000) := isub (160644309/400000000) (843949141/1250000000) (isub (4037567113/2000000000) (683882929/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6604879791/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (160644309/400000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (17/32) (9/16) (29/40) (8032961/16777216) (6604879791/10000000000) (160644309/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (29/40) ≤ t) (h4 : t ≤ (3/4)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (29/40) ≤ t ∧ t ≤ (3/4) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp23 rp24 h1 h2
  have hx2 : (263471/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (272593/524288) := imul_nn (263471/524288) (272593/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1047/2048) (4561/524288) (by norm_num) hx2
  have hc2 : (4339269809/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (273874799/312500000) := cos_encl2 _ (1047/2048) (isub (4339269809/5000000000) (273874799/312500000) (imul_nn (8721101583/10000000000) (8721431603/10000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-8512393/2000000000) (8512393/2000000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4816451113/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4968378991/10000000000) := sin_encl2 _ (1047/2048) (iadd (4816451113/10000000000) (4968378991/10000000000) (imul_nn (978464497/2000000000) (4892507619/10000000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-18967843/2500000000) (18967843/2500000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (58764787/100000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1212857991/2000000000) := imul_nn (58764787/100000000) (1212857991/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (3261351981/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (343789513/1000000000) := imul_nn (3261351981/10000000000) (343789513/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (158764787/100000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3212857991/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3261351981/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (343789513/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp25 rp26 h1 h2
  have hx3 : (52177/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (53999/65536) := imul_nn (52177/65536) (53999/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1659/2048) (911/65536) (by norm_num) hx3
  have hc3 : (6793206793/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3497623473/5000000000) := cos_encl2 _ (1659/2048) (isub (6793206793/10000000000) (3497623473/5000000000) (imul_nn (430868363/625000000) (6894559931/10000000000) pt16.1 hd3.1 (by norm_num)) (imul_px (-20137403/2000000000) (20137403/2000000000) pt16.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7146736319/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7339115337/10000000000) := sin_encl2 _ (1659/2048) (iadd (7146736319/10000000000) (7339115337/10000000000) (imul_nn (7242575921/10000000000) (1448655147/2000000000) pt16.2 hd3.1 (by norm_num)) (imul_px (-47919801/5000000000) (47919801/5000000000) pt16.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (732359/2000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1951203261/5000000000) := imul_nn (732359/2000000) (1951203261/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (770472153/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4094238813/10000000000) := imul_nn (770472153/2000000000) (4094238813/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (195382737/100000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19966696477/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3556856373/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7532133943/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp27 rp28 h1 h2
  have hx4 : (1053885/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1090371/1048576) := imul_nn (1053885/1048576) (1090371/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1047/1024) (18243/1048576) (by norm_num) hx4
  have hc4 : (5063412569/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5361146207/10000000000) := cos_encl2 _ (1047/1024) (isub (5063412569/10000000000) (5361146207/10000000000) (imul_nn (651485617/1250000000) (65158423/125000000) pt17.1 hd4.1 (by norm_num)) (imul_px (-148472367/10000000000) (148472367/10000000000) pt17.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4220976541/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (862462359/1000000000) := sin_encl2 _ (1047/1024) (iadd (4220976541/5000000000) (862462359/1000000000) (imul_nn (8532642559/10000000000) (8533934113/10000000000) pt17.2 hd4.1 (by norm_num)) (imul_px (-90689477/10000000000) (90689477/10000000000) pt17.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1160792079/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (160432899/625000000) := imul_nn (1160792079/5000000000) (160432899/625000000) hp4 hc4 (by norm_num)
  have hi4 : (96766283/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4129485187/10000000000) := imul_nn (96766283/250000000) (4129485187/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (10929928929/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22533622861/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5492182033/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1166161913/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-10562635717/10000000000) (-2390921953/2500000000) hM hS4 (by norm_num)
  have e2 := imul_nn (7963663947/10000000000) (2186553587/2500000000) hT hI4 (by norm_num)
  have e3 := icmul (1160792079/1250000000) (160432899/156250000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (3343682431/5000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (1181279009/1250000000) := iadd (3343682431/5000000000) (1181279009/1250000000) (iadd (-259897177/1000000000) (-102184183/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15848396947/10000000000) (8450108573/5000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-170824499/312500000) (-2402829639/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (96766283/62500000) (4129485187/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (4136115477/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (3441997917/5000000000) := isub (4136115477/10000000000) (3441997917/5000000000) (isub (826162249/400000000) (11183300557/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3343682431/5000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4136115477/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (17/32) (9/16) (3/4) (8032961/16777216) (3343682431/5000000000) (4136115477/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (3/4) ≤ t) (h4 : t ≤ (31/40)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/4) ≤ t ∧ t ≤ (31/40) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp30 rp31 h1 h2
  have hx2 : (136171/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (140821/262144) := imul_nn (136171/262144) (140821/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (541/1024) (2325/262144) (by norm_num) hx2
  have hc2 : (8591502207/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8681257929/10000000000) := cos_encl2 _ (541/1024) (isub (8591502207/10000000000) (8681257929/10000000000) (imul_nn (345448409/400000000) (8636549911/10000000000) pt29.1 hd2.1 (by norm_num)) (imul_px (-22354009/5000000000) (22354009/5000000000) pt29.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2482018261/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1023486573/2000000000) := sin_encl2 _ (541/1024) (iadd (2482018261/5000000000) (1023486573/2000000000) (imul_nn (2520317781/5000000000) (201633353/400000000) pt29.2 hd2.1 (by norm_num)) (imul_px (-59843/7812500) (59843/7812500) pt29.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (600966741/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6138577799/10000000000) := imul_nn (600966741/1000000000) (6138577799/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5425457/15625000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (723714467/2000000000) := imul_nn (5425457/15625000) (723714467/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1600966741/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16138577799/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5425457/15625000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (723714467/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp33 rp34 h1 h2
  have hx3 : (863983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (893201/1048576) := imul_nn (863983/1048576) (893201/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (429/512) (14609/1048576) (by norm_num) hx3
  have hc3 : (3293061201/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3396934853/5000000000) := cos_encl2 _ (429/512) (isub (3293061201/5000000000) (3396934853/5000000000) (imul_nn (3344835697/5000000000) (3345160357/5000000000) pt32.1 hd3.1 (by norm_num)) (imul_px (-1617953/156250000) (1617953/156250000) pt32.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7338402939/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (301021857/400000000) := sin_encl2 _ (429/512) (iadd (7338402939/10000000000) (301021857/400000000) (imul_nn (3715807007/5000000000) (148646707/200000000) pt32.2 hd3.1 (by norm_num)) (imul_px (-3728443/400000000) (3728443/400000000) pt32.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1868891317/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3922443649/10000000000) := imul_nn (1868891317/5000000000) (3922443649/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2082359953/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2172438761/5000000000) := imul_nn (2082359953/5000000000) (2172438761/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4936862511/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2507627681/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3818506193/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7963449857/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp36 rp37 h1 h2
  have hx4 : (545113/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (563367/524288) := imul_nn (545113/524288) (563367/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2165/2048) (9127/524288) (by norm_num) hx4
  have hc4 : (4761384309/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5065364689/10000000000) := cos_encl2 _ (2165/2048) (isub (4761384309/10000000000) (5065364689/10000000000) (imul_nn (4913002219/10000000000) (4913746779/10000000000) pt35.1 hd4.1 (by norm_num)) (imul_px (-15161791/1000000000) (15161791/1000000000) pt35.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4311311437/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (219875581/250000000) := sin_encl2 _ (2165/2048) (iadd (4311311437/5000000000) (219875581/250000000) (imul_nn (8708163201/10000000000) (8709482913/10000000000) pt35.2 hd4.1 (by norm_num)) (imul_px (-85540327/10000000000) (85540327/10000000000) pt35.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2329678141/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2532682949/10000000000) := imul_nn (2329678141/10000000000) (2532682949/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (168757107/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4397512669/10000000000) := imul_nn (168757107/400000000) (4397512669/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4415425637/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22593704397/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11855940061/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6180481263/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp39 rp40 h1 h2
  have hx5 : (4943/4096) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (5109/4096) := imul_nn (4943/4096) (5109/4096) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2513/2048) (83/4096) (by norm_num) hx5
  have hc5 : (397335571/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3560941013/10000000000) := cos_encl2 _ (2513/2048) (isub (397335571/1250000000) (3560941013/10000000000) (imul_nn (3369466829/10000000000) (105317461/312500000) pt38.1 hd5.1 (by norm_num)) (imul_px (-190782261/10000000000) (190782261/10000000000) pt38.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2336191219/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2370820359/2500000000) := sin_encl2 _ (2513/2048) (iadd (2336191219/2500000000) (2370820359/2500000000) (imul_nn (2353264167/2500000000) (2353747411/2500000000) pt38.2 hd5.1 (by norm_num)) (imul_px (-4268237/625000000) (4268237/625000000) pt38.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1386247853/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (398125463/2500000000) := imul_nn (1386247853/10000000000) (398125463/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2037660543/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2120527017/5000000000) := imul_nn (2037660543/5000000000) (2120527017/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (11731688019/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (24186206249/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (15931261147/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (207525207/125000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-3869793/3200000) (-88789631/78125000) hM hS5 (by norm_num)
  have e2 := imul_nn (597422293/500000000) (6433281417/5000000000) hT hI5 (by norm_num)
  have e3 := icmul (1386247853/2000000000) (398125463/500000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (3393291/5000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (4731999663/5000000000) := iadd (3393291/5000000) (4731999663/5000000000) (iadd (-28931453/2000000000) (750745033/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4399383007/2500000000) (18744309843/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-207525207/250000000) (-3858352309/5000000000) hM hI5 (by norm_num)
  have f3 := icmul (2037660543/1000000000) (2120527017/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (1027241619/2500000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (6668712693/10000000000) := isub (1027241619/2500000000) (6668712693/10000000000) (isub (12657118323/5000000000) (27045318123/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3393291/5000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1027241619/2500000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (33/64) (31/40) (3751501/8388608) (3393291/5000000) (1027241619/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (3/4) ≤ t) (h4 : t ≤ (31/40)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/4) ≤ t ∧ t ≤ (31/40) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp41 rp42 h1 h2
  have hx2 : (136171/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (140821/262144) := imul_nn (136171/262144) (140821/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (541/1024) (2325/262144) (by norm_num) hx2
  have hc2 : (8591502207/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8681257929/10000000000) := cos_encl2 _ (541/1024) (isub (8591502207/10000000000) (8681257929/10000000000) (imul_nn (345448409/400000000) (8636549911/10000000000) pt29.1 hd2.1 (by norm_num)) (imul_px (-22354009/5000000000) (22354009/5000000000) pt29.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2482018261/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1023486573/2000000000) := sin_encl2 _ (541/1024) (iadd (2482018261/5000000000) (1023486573/2000000000) (imul_nn (2520317781/5000000000) (201633353/400000000) pt29.2 hd2.1 (by norm_num)) (imul_px (-59843/7812500) (59843/7812500) pt29.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2972465559/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3036226601/5000000000) := imul_nn (2972465559/5000000000) (3036226601/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (429361107/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (357959317/1000000000) := imul_nn (429361107/1250000000) (357959317/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (7972465559/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8036226601/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (429361107/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (357959317/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3 : (863983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (893201/1048576) := imul_nn (863983/1048576) (893201/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (429/512) (14609/1048576) (by norm_num) hx3
  have hc3 : (3293061201/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3396934853/5000000000) := cos_encl2 _ (429/512) (isub (3293061201/5000000000) (3396934853/5000000000) (imul_nn (3344835697/5000000000) (3345160357/5000000000) pt32.1 hd3.1 (by norm_num)) (imul_px (-1617953/156250000) (1617953/156250000) pt32.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7338402939/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (301021857/400000000) := sin_encl2 _ (429/512) (iadd (7338402939/10000000000) (301021857/400000000) (imul_nn (3715807007/5000000000) (148646707/200000000) pt32.2 hd3.1 (by norm_num)) (imul_px (-3728443/400000000) (3728443/400000000) pt32.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1837084057/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (963921561/2500000000) := imul_nn (1837084057/5000000000) (963921561/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (4093839203/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1067732643/2500000000) := imul_nn (4093839203/10000000000) (1067732643/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (613096851/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9964069723/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7528728059/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3925261871/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp45 rp46 h1 h2
  have hx4 : (545113/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (563367/524288) := imul_nn (545113/524288) (563367/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2165/2048) (9127/524288) (by norm_num) hx4
  have hc4 : (4761384309/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5065364689/10000000000) := cos_encl2 _ (2165/2048) (isub (4761384309/10000000000) (5065364689/10000000000) (imul_nn (4913002219/10000000000) (4913746779/10000000000) pt35.1 hd4.1 (by norm_num)) (imul_px (-15161791/1000000000) (15161791/1000000000) pt35.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4311311437/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (219875581/250000000) := sin_encl2 _ (2165/2048) (iadd (4311311437/5000000000) (219875581/250000000) (imul_nn (8708163201/10000000000) (8709482913/10000000000) pt35.2 hd4.1 (by norm_num)) (imul_px (-85540327/10000000000) (85540327/10000000000) pt35.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (284969737/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2478412961/10000000000) := imul_nn (284969737/1250000000) (2478412961/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (412852467/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4303283363/10000000000) := imul_nn (412852467/1000000000) (4303283363/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2737357141/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22406552407/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11657252729/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2430761421/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-10853173823/10000000000) (-5132544639/5000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (4371469773/5000000000) (9419200507/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (284969737/312500000) (2478412961/2500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (7008797307/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (9067763073/10000000000) := iadd (7008797307/10000000000) (9067763073/10000000000) (iadd (-2110234277/10000000000) (-845888771/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8212071423/5000000000) (4341269529/2500000000) hT hS4 (by norm_num)
  have f2 := imul_py (-5887000317/10000000000) (-85380269/156250000) hM hI4 (by norm_num)
  have f3 := icmul (412852467/250000000) (4303283363/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (467534661/1000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (6737979753/10000000000) := isub (467534661/1000000000) (6737979753/10000000000) (isub (10944240031/5000000000) (23252078433/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7008797307/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (467534661/1000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (33/64) (17/32) (31/40) (2052215/4194304) (7008797307/10000000000) (467534661/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (31/40) ≤ t) (h4 : t ≤ (4/5)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (31/40) ≤ t ∧ t ≤ (4/5) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp30 rp31 h1 h2
  have hx2 : (563283/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (581549/1048576) := imul_nn (563283/1048576) (581549/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (559/1024) (9133/1048576) (by norm_num) hx2
  have hc2 : (340042679/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (859183243/1000000000) := cos_encl2 _ (559/1024) (isub (340042679/400000000) (859183243/1000000000) (imul_nn (854628761/1000000000) (1709322359/2000000000) pt47.1 hd2.1 (by norm_num)) (imul_px (-9044127/2000000000) (9044127/2000000000) pt47.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2558612231/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1053260359/2000000000) := sin_encl2 _ (559/1024) (iadd (2558612231/5000000000) (1053260359/2000000000) (imul_nn (5191664661/10000000000) (1297965399/2500000000) pt47.2 hd2.1 (by norm_num)) (imul_px (-74440199/10000000000) (74440199/10000000000) pt47.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (92912639/156250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6075344407/10000000000) := imul_nn (92912639/156250000) (6075344407/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (894861467/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3723838589/10000000000) := imul_nn (894861467/2500000000) (3723838589/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (249162639/156250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16075344407/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (894861467/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3723838589/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp33 rp34 h1 h2
  have hx3 : (892783/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (921745/1048576) := imul_nn (892783/1048576) (921745/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (443/512) (14481/1048576) (by norm_num) hx3
  have hc3 : (6378869337/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6589746611/10000000000) := cos_encl2 _ (443/512) (isub (6378869337/10000000000) (6589746611/10000000000) (imul_nn (3241999393/5000000000) (3242308581/5000000000) pt48.1 hd3.1 (by norm_num)) (imul_px (-105129449/10000000000) (105129449/10000000000) pt48.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3761096581/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1540405253/2000000000) := sin_encl2 _ (443/512) (iadd (3761096581/5000000000) (1540405253/2000000000) (imul_nn (7611746749/10000000000) (3806236339/5000000000) pt48.2 hd3.1 (by norm_num)) (imul_px (-89553587/10000000000) (89553587/10000000000) pt48.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3620161543/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (380459309/1000000000) := imul_nn (3620161543/10000000000) (380459309/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (4269025271/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (889353647/2000000000) := imul_nn (4269025271/10000000000) (889353647/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (19566570439/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19879937497/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7848471139/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1021325853/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp36 rp37 h1 h2
  have hx4 : (1126567/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1163097/1048576) := imul_nn (1126567/1048576) (1163097/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (559/512) (18265/1048576) (by norm_num) hx4
  have hc4 : (2226815301/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2381749727/5000000000) := cos_encl2 _ (559/512) (isub (2226815301/5000000000) (2381749727/5000000000) (imul_nn (2304107711/5000000000) (2304457317/5000000000) pt49.1 hd4.1 (by norm_num)) (imul_px (-7729241/500000000) (7729241/500000000) pt49.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4396468359/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8954847157/10000000000) := sin_encl2 _ (559/512) (iadd (4396468359/5000000000) (8954847157/10000000000) (imul_nn (2218304691/2500000000) (8874565111/10000000000) pt49.2 hd4.1 (by norm_num)) (imul_px (-40141023/5000000000) (40141023/5000000000) pt49.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (544774649/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (476350059/2000000000) := imul_nn (544774649/2500000000) (476350059/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (860451967/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4477424647/10000000000) := imul_nn (860451967/2000000000) (4477424647/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4349133807/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1391355487/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6075365487/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12648031471/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp39 rp40 h1 h2
  have hx5 : (1307903/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1350401/1048576) := imul_nn (1307903/1048576) (1350401/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (649/512) (21249/1048576) (by norm_num) hx5
  have hc5 : (2791916637/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1589666501/5000000000) := cos_encl2 _ (649/512) (isub (2791916637/10000000000) (1589666501/5000000000) (imul_nn (23322799/78125000) (2985931367/10000000000) pt50.1 hd5.1 (by norm_num)) (imul_px (-38680327/2000000000) (38680327/2000000000) pt50.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9481336611/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4802156891/5000000000) := sin_encl2 _ (649/512) (iadd (9481336611/10000000000) (4802156891/5000000000) (imul_nn (9541845393/10000000000) (1908761/2000000) pt50.2 hd5.1 (by norm_num)) (imul_px (-30254391/5000000000) (30254391/5000000000) pt50.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1217575497/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (284368299/2000000000) := imul_nn (1217575497/10000000000) (284368299/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (413488103/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (859036273/2000000000) := imul_nn (413488103/1000000000) (859036273/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (5740811133/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (23683529287/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4071403001/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4235803209/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-2960441161/2500000000) (-1112282157/1000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (12621349303/10000000000) (13554570269/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (1217575497/2000000000) (284368299/400000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (6706506/9765625) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (4770478087/5000000000) := iadd (6706506/9765625) (4770478087/5000000000) (iadd (779584659/10000000000) (2431748699/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1112282157/625000000) (1894682343/1000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-4235803209/5000000000) (-3944171657/5000000000) hM hI5 (by norm_num)
  have f3 := icmul (413488103/200000000) (859036273/400000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (4208951001/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (3372012349/5000000000) := isub (4208951001/10000000000) (3372012349/5000000000) (isub (12842428913/5000000000) (3427303731/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6706506/9765625)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4208951001/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (33/64) (4/5) (3751501/8388608) (6706506/9765625) (4208951001/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (31/40) ≤ t) (h4 : t ≤ (4/5)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (31/40) ≤ t ∧ t ≤ (4/5) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp41 rp42 h1 h2
  have hx2 : (563283/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (581549/1048576) := imul_nn (563283/1048576) (581549/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (559/1024) (9133/1048576) (by norm_num) hx2
  have hc2 : (340042679/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (859183243/1000000000) := cos_encl2 _ (559/1024) (isub (340042679/400000000) (859183243/1000000000) (imul_nn (854628761/1000000000) (1709322359/2000000000) pt47.1 hd2.1 (by norm_num)) (imul_px (-9044127/2000000000) (9044127/2000000000) pt47.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2558612231/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1053260359/2000000000) := sin_encl2 _ (559/1024) (iadd (2558612231/5000000000) (1053260359/2000000000) (imul_nn (5191664661/10000000000) (1297965399/2500000000) pt47.2 hd2.1 (by norm_num)) (imul_px (-74440199/10000000000) (74440199/10000000000) pt47.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2941177013/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6009900959/10000000000) := imul_nn (2941177013/5000000000) (6009900959/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (708177597/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (7367451/20000000) := imul_nn (708177597/2000000000) (7367451/20000000) hp2 hs2 (by norm_num)
  have hS2 : (7941177013/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16009900959/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (708177597/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (7367451/20000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3 : (892783/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (921745/1048576) := imul_nn (892783/1048576) (921745/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (443/512) (14481/1048576) (by norm_num) hx3
  have hc3 : (6378869337/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6589746611/10000000000) := cos_encl2 _ (443/512) (isub (6378869337/10000000000) (6589746611/10000000000) (imul_nn (3241999393/5000000000) (3242308581/5000000000) pt48.1 hd3.1 (by norm_num)) (imul_px (-105129449/10000000000) (105129449/10000000000) pt48.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3761096581/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1540405253/2000000000) := sin_encl2 _ (443/512) (iadd (3761096581/5000000000) (1540405253/2000000000) (imul_nn (7611746749/10000000000) (3806236339/5000000000) pt48.2 hd3.1 (by norm_num)) (imul_px (-89553587/10000000000) (89553587/10000000000) pt48.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3558548853/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (149593657/400000000) := imul_nn (3558548853/10000000000) (149593657/400000000) hp3 hc3 (by norm_num)
  have hi3 : (2098184681/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1092771793/2500000000) := imul_nn (2098184681/5000000000) (1092771793/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (19440902879/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1234358899/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7737257347/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7866028/9765625) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp45 rp46 h1 h2
  have hx4 : (1126567/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1163097/1048576) := imul_nn (1126567/1048576) (1163097/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (559/512) (18265/1048576) (by norm_num) hx4
  have hc4 : (2226815301/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2381749727/5000000000) := cos_encl2 _ (559/512) (isub (2226815301/5000000000) (2381749727/5000000000) (imul_nn (2304107711/5000000000) (2304457317/5000000000) pt49.1 hd4.1 (by norm_num)) (imul_px (-7729241/500000000) (7729241/500000000) pt49.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4396468359/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8954847157/10000000000) := sin_encl2 _ (559/512) (iadd (4396468359/5000000000) (8954847157/10000000000) (imul_nn (2218304691/2500000000) (8874565111/10000000000) pt49.2 hd4.1 (by norm_num)) (imul_px (-40141023/5000000000) (40141023/5000000000) pt49.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2132404963/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (291339309/1250000000) := imul_nn (2132404963/10000000000) (291339309/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (526258899/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4381482997/10000000000) := imul_nn (526258899/1250000000) (4381482997/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (10786653921/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2760057107/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11947328539/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12436295669/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-1069522129/1000000000) (-202249761/200000000) hM hS4 (by norm_num)
  have e2 := imul_nn (9259179617/10000000000) (1243629567/1250000000) hT hI4 (by norm_num)
  have e3 := icmul (2132404963/2500000000) (291339309/312500000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (7093578179/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (4579703187/5000000000) := iadd (7093578179/10000000000) (4579703187/5000000000) (iadd (-1436041673/10000000000) (-81725757/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16719313577/10000000000) (3532873097/2000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-1204766143/2000000000) (-1400077563/2500000000) hM hI4 (by norm_num)
  have f3 := icmul (526258899/312500000) (4381482997/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (4793691841/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (855988929/1250000000) := isub (4793691841/10000000000) (855988929/1250000000) (isub (22319623829/10000000000) (118440981/50000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7093578179/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4793691841/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (33/64) (17/32) (4/5) (2052215/4194304) (7093578179/10000000000) (4793691841/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx8 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3/4) ≤ t) (h4 : t ≤ (31/40)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/4) ≤ t ∧ t ≤ (31/40) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp23 rp24 h1 h2
  have hx2 : (136171/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (140821/262144) := imul_nn (136171/262144) (140821/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (541/1024) (2325/262144) (by norm_num) hx2
  have hc2 : (8591502207/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8681257929/10000000000) := cos_encl2 _ (541/1024) (isub (8591502207/10000000000) (8681257929/10000000000) (imul_nn (345448409/400000000) (8636549911/10000000000) pt29.1 hd2.1 (by norm_num)) (imul_px (-22354009/5000000000) (22354009/5000000000) pt29.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2482018261/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1023486573/2000000000) := sin_encl2 _ (541/1024) (iadd (2482018261/5000000000) (1023486573/2000000000) (imul_nn (2520317781/5000000000) (201633353/400000000) pt29.2 hd2.1 (by norm_num)) (imul_px (-59843/7812500) (59843/7812500) pt29.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5817543267/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (187720019/312500000) := imul_nn (5817543267/10000000000) (187720019/312500000) hp2 hc2 (by norm_num)
  have hi2 : (672257227/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3541033717/10000000000) := imul_nn (672257227/2000000000) (3541033717/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15817543267/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (500220019/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (672257227/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3541033717/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp25 rp26 h1 h2
  have hx3 : (863983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (893201/1048576) := imul_nn (863983/1048576) (893201/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (429/512) (14609/1048576) (by norm_num) hx3
  have hc3 : (3293061201/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3396934853/5000000000) := cos_encl2 _ (429/512) (isub (3293061201/5000000000) (3396934853/5000000000) (imul_nn (3344835697/5000000000) (3345160357/5000000000) pt32.1 hd3.1 (by norm_num)) (imul_px (-1617953/156250000) (1617953/156250000) pt32.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7338402939/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (301021857/400000000) := sin_encl2 _ (429/512) (iadd (7338402939/10000000000) (301021857/400000000) (imul_nn (3715807007/5000000000) (148646707/200000000) pt32.2 hd3.1 (by norm_num)) (imul_px (-3728443/400000000) (3728443/400000000) pt32.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3550168693/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3790065119/10000000000) := imul_nn (3550168693/10000000000) (3790065119/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (494459539/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2099121137/5000000000) := imul_nn (494459539/1250000000) (2099121137/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (484192799/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19797105727/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7316962447/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7739275991/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp27 rp28 h1 h2
  have hx4 : (545113/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (563367/524288) := imul_nn (545113/524288) (563367/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2165/2048) (9127/524288) (by norm_num) hx4
  have hc4 : (4761384309/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5065364689/10000000000) := cos_encl2 _ (2165/2048) (isub (4761384309/10000000000) (5065364689/10000000000) (imul_nn (4913002219/10000000000) (4913746779/10000000000) pt35.1 hd4.1 (by norm_num)) (imul_px (-15161791/1000000000) (15161791/1000000000) pt35.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4311311437/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (219875581/250000000) := sin_encl2 _ (2165/2048) (iadd (4311311437/5000000000) (219875581/250000000) (imul_nn (8708163201/10000000000) (8709482913/10000000000) pt35.2 hd4.1 (by norm_num)) (imul_px (-85540327/10000000000) (85540327/10000000000) pt35.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (436620727/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (485061133/2000000000) := imul_nn (436620727/2000000000) (485061133/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1976744379/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1052768211/2500000000) := imul_nn (1976744379/5000000000) (1052768211/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (4310163119/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (173612589/78125000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2254090241/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2390069767/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-520837767/500000000) (-4714240911/5000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (8452838403/10000000000) (2315380087/2500000000) hT hI4 (by norm_num)
  have e3 := icmul (436620727/500000000) (485061133/500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (6768497603/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (4767130593/5000000000) := iadd (6768497603/10000000000) (4767130593/5000000000) (iadd (-1963916937/10000000000) (-83480737/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1010194481/625000000) (17222368829/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-5601726017/10000000000) (-2465411201/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (1976744379/1250000000) (1052768211/625000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (2124821361/5000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (3505069907/5000000000) := isub (2124821361/5000000000) (3505069907/5000000000) (isub (10546967049/5000000000) (11412047423/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6768497603/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2124821361/5000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (17/32) (9/16) (31/40) (8032961/16777216) (6768497603/10000000000) (2124821361/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx9 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (31/40) ≤ t) (h4 : t ≤ (4/5)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (31/40) ≤ t ∧ t ≤ (4/5) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp23 rp24 h1 h2
  have hx2 : (563283/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (581549/1048576) := imul_nn (563283/1048576) (581549/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (559/1024) (9133/1048576) (by norm_num) hx2
  have hc2 : (340042679/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (859183243/1000000000) := cos_encl2 _ (559/1024) (isub (340042679/400000000) (859183243/1000000000) (imul_nn (854628761/1000000000) (1709322359/2000000000) pt47.1 hd2.1 (by norm_num)) (imul_px (-9044127/2000000000) (9044127/2000000000) pt47.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2558612231/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1053260359/2000000000) := sin_encl2 _ (559/1024) (iadd (2558612231/5000000000) (1053260359/2000000000) (imul_nn (5191664661/10000000000) (1297965399/2500000000) pt47.2 hd2.1 (by norm_num)) (imul_px (-74440199/10000000000) (74440199/10000000000) pt47.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (230252283/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5945162179/10000000000) := imul_nn (230252283/400000000) (5945162179/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3465013917/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3644044331/10000000000) := imul_nn (3465013917/10000000000) (3644044331/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (630252283/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15945162179/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3465013917/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3644044331/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp25 rp26 h1 h2
  have hx3 : (892783/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (921745/1048576) := imul_nn (892783/1048576) (921745/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (443/512) (14481/1048576) (by norm_num) hx3
  have hc3 : (6378869337/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6589746611/10000000000) := cos_encl2 _ (443/512) (isub (6378869337/10000000000) (6589746611/10000000000) (imul_nn (3241999393/5000000000) (3242308581/5000000000) pt48.1 hd3.1 (by norm_num)) (imul_px (-105129449/10000000000) (105129449/10000000000) pt48.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3761096581/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1540405253/2000000000) := sin_encl2 _ (443/512) (iadd (3761096581/5000000000) (1540405253/2000000000) (imul_nn (7611746749/10000000000) (3806236339/5000000000) pt48.2 hd3.1 (by norm_num)) (imul_px (-89553587/10000000000) (89553587/10000000000) pt48.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (429806433/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3676191899/10000000000) := imul_nn (429806433/1250000000) (3676191899/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2027373091/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2148347139/5000000000) := imul_nn (2027373091/5000000000) (2148347139/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (19194758539/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9810677039/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7519760099/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7940738609/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp27 rp28 h1 h2
  have hx4 : (1126567/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1163097/1048576) := imul_nn (1126567/1048576) (1163097/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (559/512) (18265/1048576) (by norm_num) hx4
  have hc4 : (2226815301/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2381749727/5000000000) := cos_encl2 _ (559/512) (isub (2226815301/5000000000) (2381749727/5000000000) (imul_nn (2304107711/5000000000) (2304457317/5000000000) pt49.1 hd4.1 (by norm_num)) (imul_px (-7729241/500000000) (7729241/500000000) pt49.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4396468359/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8954847157/10000000000) := sin_encl2 _ (559/512) (iadd (4396468359/5000000000) (8954847157/10000000000) (imul_nn (2218304691/2500000000) (8874565111/10000000000) pt49.2 hd4.1 (by norm_num)) (imul_px (-40141023/5000000000) (40141023/5000000000) pt49.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2041997983/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2280772051/10000000000) := imul_nn (2041997983/10000000000) (2280772051/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (161263119/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4287596821/10000000000) := imul_nn (161263119/400000000) (4287596821/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (10618378261/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (21902126129/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5775669037/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1222833543/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp51 rp52 h1 h2
  have hx5 : (1307903/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1350401/1048576) := imul_nn (1307903/1048576) (1350401/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (649/512) (21249/1048576) (by norm_num) hx5
  have hc5 : (2791916637/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1589666501/5000000000) := cos_encl2 _ (649/512) (isub (2791916637/10000000000) (1589666501/5000000000) (imul_nn (23322799/78125000) (2985931367/10000000000) pt50.1 hd5.1 (by norm_num)) (imul_px (-38680327/2000000000) (38680327/2000000000) pt50.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9481336611/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4802156891/5000000000) := sin_encl2 _ (649/512) (iadd (9481336611/10000000000) (4802156891/5000000000) (imul_nn (9541845393/10000000000) (1908761/2000000) pt50.2 hd5.1 (by norm_num)) (imul_px (-30254391/5000000000) (30254391/5000000000) pt50.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (112909799/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1352098511/10000000000) := imul_nn (112909799/1000000000) (1352098511/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3834411807/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4084497709/10000000000) := imul_nn (3834411807/10000000000) (4084497709/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1397865907/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18167363/7812500) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (15385749881/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16312833139/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-54502089/50000000) (-9785061349/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (11923956157/10000000000) (815641657/625000000) hT hI5 (by norm_num)
  have e3 := icmul (112909799/200000000) (1352098511/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (6669028307/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (5012848859/5000000000) := iadd (6669028307/10000000000) (5012848859/5000000000) (iadd (1023538357/10000000000) (3265205163/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8666768623/5000000000) (18167363/9765625) hT hS5 (by norm_num)
  have f2 := imul_py (-3823320267/5000000000) (-1682816393/2500000000) hM hI5 (by norm_num)
  have f3 := icmul (3834411807/2000000000) (4084497709/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (3642314273/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (7077961211/10000000000) := isub (3642314273/10000000000) (7077961211/10000000000) (isub (12032401409/5000000000) (13125010123/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6669028307/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3642314273/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (17/32) (9/16) (4/5) (7134971/16777216) (6669028307/10000000000) (3642314273/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (7/10) ≤ t) (h4 : t ≤ (4/5)) : ZC σ t := by
  rcases le_total t (3/4) with g1 | g1
  · 
    rcases le_total σ (17/32) with g2 | g2
    · 
      rcases le_total t (29/40) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      rcases le_total t (29/40) with g4 | g4
      · 
        exact bx2 σ t g2 h2 h3 g4
      · 
        exact bx3 σ t g2 h2 g4 g1
  · 
    rcases le_total σ (17/32) with g5 | g5
    · 
      rcases le_total t (31/40) with g6 | g6
      · 
        rcases le_total σ (33/64) with g7 | g7
        · 
          exact bx4 σ t h1 g7 g1 g6
        · 
          exact bx5 σ t g7 g5 g1 g6
      · 
        rcases le_total σ (33/64) with g8 | g8
        · 
          exact bx6 σ t h1 g8 g6 h4
        · 
          exact bx7 σ t g8 g5 g6 h4
    · 
      rcases le_total t (31/40) with g9 | g9
      · 
        exact bx8 σ t g5 h2 g1 g9
      · 
        exact bx9 σ t g5 h2 g9 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (9/16) → (7/10) ≤ |s.im| → |s.im| ≤ (4/5) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T080_c7
end EM

#print axioms EM.RB_T080_c7.zeta_ne_zero_rect
