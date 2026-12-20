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

namespace RB_T100_c20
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

theorem pt0 : ((7946632077/10000000000) ≤ Real.cos (167/256) ∧ Real.cos (167/256) ≤ (3973316039/5000000000)) ∧ ((189703301/312500000) ≤ Real.sin (167/256) ∧ Real.sin (167/256) ≤ (6070505633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2556155583/5000000000) ≤ Real.cos (1059/1024) ∧ Real.cos (1059/1024) ≤ (5112311167/10000000000)) ∧ ((2148608191/2500000000) ≤ Real.sin (1059/1024) ∧ Real.sin (1059/1024) ≤ (1718886553/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((525016203/2000000000) ≤ Real.cos (2673/2048) ∧ Real.cos (2673/2048) ≤ (328135127/1250000000)) ∧ ((2412324471/2500000000) ≤ Real.sin (2673/2048) ∧ Real.sin (2673/2048) ≤ (1929859577/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((2173081/39062500) ≤ Real.cos (3103/2048) ∧ Real.cos (3103/2048) ≤ (556308737/10000000000)) ∧ ((4992257019/5000000000) ≤ Real.sin (3103/2048) ∧ Real.sin (3103/2048) ≤ (9984514039/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-579769837/5000000000) ≤ Real.cos (3455/2048) ∧ Real.cos (3455/2048) ≤ (-1159539673/10000000000)) ∧ ((2483136471/2500000000) ≤ Real.sin (3455/2048) ∧ Real.sin (3455/2048) ≤ (1986509177/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-258273773/1000000000) ≤ Real.cos (469/256) ∧ Real.cos (469/256) ≤ (-2582737729/10000000000)) ∧ ((1932143533/2000000000) ≤ Real.sin (469/256) ∧ Real.sin (469/256) ≤ (4830358833/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-58930569/156250000) ≤ Real.cos (4009/2048) ∧ Real.cos (4009/2048) ≤ (-754311283/2000000000)) ∧ ((9261498917/10000000000) ≤ Real.sin (4009/2048) ∧ Real.sin (4009/2048) ≤ (4630749459/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 33 64 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 32 64 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((3956956177/5000000000) ≤ Real.cos (1347/2048) ∧ Real.cos (1347/2048) ≤ (1582782471/2000000000)) ∧ ((611309997/1000000000) ≤ Real.sin (1347/2048) ∧ Real.sin (1347/2048) ≤ (6113099971/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt22 : ((1259144419/2500000000) ≤ Real.cos (267/256) ∧ Real.cos (267/256) ≤ (5036577677/10000000000)) ∧ ((431951633/500000000) ≤ Real.sin (267/256) ∧ Real.sin (267/256) ≤ (8639032661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt23 : ((2521276983/10000000000) ≤ Real.cos (2695/2048) ∧ Real.cos (2695/2048) ≤ (315159623/1250000000)) ∧ ((9676939721/10000000000) ≤ Real.sin (2695/2048) ∧ Real.sin (2695/2048) ≤ (4838469861/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((85902157/2000000000) ≤ Real.cos (3129/2048) ∧ Real.cos (3129/2048) ≤ (214755393/5000000000)) ∧ ((4995385883/5000000000) ≤ Real.sin (3129/2048) ∧ Real.sin (3129/2048) ≤ (9990771767/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt25 : ((-1295223601/10000000000) ≤ Real.cos (3483/2048) ∧ Real.cos (3483/2048) ≤ (-3238059/25000000)) ∧ ((4957882507/5000000000) ≤ Real.sin (3483/2048) ∧ Real.sin (3483/2048) ≤ (1983153003/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((-2728667839/10000000000) ≤ Real.cos (3783/2048) ∧ Real.cos (3783/2048) ≤ (-1364333919/5000000000)) ∧ ((75160299/78125000) ≤ Real.sin (3783/2048) ∧ Real.sin (3783/2048) ≤ (9620518273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((-1960146743/5000000000) ≤ Real.cos (2021/1024) ∧ Real.cos (2021/1024) ≤ (-784058697/2000000000)) ∧ ((4599763553/5000000000) ≤ Real.sin (2021/1024) ∧ Real.sin (2021/1024) ≤ (9199527107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((-2461163669/5000000000) ≤ Real.cos (4271/2048) ∧ Real.cos (4271/2048) ≤ (-4922327337/10000000000)) ∧ ((4352318163/5000000000) ≤ Real.sin (4271/2048) ∧ Real.sin (4271/2048) ≤ (8704636327/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp29 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 33 64 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 32 64 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt31 : ((-1441886897/2500000000) ≤ Real.cos (1119/512) ∧ Real.cos (1119/512) ≤ (-5767547587/10000000000)) ∧ ((1021146681/1250000000) ≤ Real.sin (1119/512) ∧ Real.sin (1119/512) ≤ (8169173449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp32 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 33 64 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 32 64 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt44 : ((7877957763/10000000000) ≤ Real.cos (1359/2048) ∧ Real.cos (1359/2048) ≤ (1969489441/2500000000)) ∧ ((6159365347/10000000000) ≤ Real.sin (1359/2048) ∧ Real.sin (1359/2048) ≤ (1539841337/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp45 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt47 : ((4964694263/10000000000) ≤ Real.cos (2153/2048) ∧ Real.cos (2153/2048) ≤ (620586783/1250000000)) ∧ ((2170135521/2500000000) ≤ Real.sin (2153/2048) ∧ Real.sin (2153/2048) ≤ (1736108417/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp48 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt50 : ((2417182011/10000000000) ≤ Real.cos (2717/2048) ∧ Real.cos (2717/2048) ≤ (604295503/2500000000)) ∧ ((4851732451/5000000000) ≤ Real.sin (2717/2048) ∧ Real.sin (2717/2048) ≤ (9703464903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((6150483/200000000) ≤ Real.cos (1577/1024) ∧ Real.cos (1577/1024) ≤ (307524151/10000000000)) ∧ ((4997635163/5000000000) ≤ Real.sin (1577/1024) ∧ Real.sin (1577/1024) ≤ (9995270327/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp54 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((-17943723/125000000) ≤ Real.cos (439/256) ∧ Real.cos (439/256) ≤ (-1435497839/10000000000)) ∧ ((989643097/1000000000) ≤ Real.sin (439/256) ∧ Real.sin (439/256) ≤ (9896430971/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((-2873972767/10000000000) ≤ Real.cos (1907/1024) ∧ Real.cos (1907/1024) ≤ (-1436986383/5000000000)) ∧ ((1915622933/2000000000) ≤ Real.sin (1907/1024) ∧ Real.sin (1907/1024) ≤ (4789057333/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((7844761759/10000000000) ≤ Real.cos (685/1024) ∧ Real.cos (685/1024) ≤ (49029761/62500000)) ∧ ((1550397387/2500000000) ≤ Real.sin (685/1024) ∧ Real.sin (685/1024) ≤ (6201589549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((19094569/39062500) ≤ Real.cos (2171/2048) ∧ Real.cos (2171/2048) ≤ (977641933/2000000000)) ∧ ((1090480157/1250000000) ≤ Real.sin (2171/2048) ∧ Real.sin (2171/2048) ≤ (8723841257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((2312808113/10000000000) ≤ Real.cos (2739/2048) ∧ Real.cos (2739/2048) ≤ (1156404057/5000000000)) ∧ ((9728870367/10000000000) ≤ Real.sin (2739/2048) ∧ Real.sin (2739/2048) ≤ (304027199/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((180609697/10000000000) ≤ Real.cos (795/512) ∧ Real.cos (795/512) ≤ (90304849/5000000000)) ∧ ((9998368873/10000000000) ≤ Real.sin (795/512) ∧ Real.sin (795/512) ≤ (4999184437/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-393871063/2500000000) ≤ Real.cos (3541/2048) ∧ Real.cos (3541/2048) ≤ (-1575484251/10000000000)) ∧ ((79000901/80000000) ≤ Real.sin (3541/2048) ∧ Real.sin (3541/2048) ≤ (4937556313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-1509309611/5000000000) ≤ Real.cos (3845/2048) ∧ Real.cos (3845/2048) ≤ (-3018619221/10000000000)) ∧ ((9533516559/10000000000) ≤ Real.sin (3845/2048) ∧ Real.sin (3845/2048) ≤ (119168957/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (15/16) ≤ t) (h4 : t ≤ (121/128)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (15/16) ≤ t ∧ t ≤ (121/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (340497/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (343535/524288) := imul_nn (340497/524288) (343535/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (167/256) (1519/524288) (by norm_num) hx2
  have hc2 : (63432087/80000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7964219927/10000000000) := cos_encl2 _ (167/256) (isub (63432087/80000000) (7964219927/10000000000) (imul_nn (1986649681/2500000000) (3973316039/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-17587849/10000000000) (17587849/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6047456673/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6093529113/10000000000) := sin_encl2 _ (167/256) (iadd (6047456673/10000000000) (6093529113/10000000000) (imul_nn (6070480153/10000000000) (6070505633/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-575587/250000000) (575587/250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5546261539/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1126311049/2000000000) := imul_nn (5546261539/10000000000) (1126311049/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (423013373/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2154388387/5000000000) := imul_nn (423013373/1000000000) (2154388387/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15546261539/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3126311049/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (423013373/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2154388387/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (269963/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (272245/262144) := imul_nn (269963/262144) (272245/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1059/1024) (1141/262144) (by norm_num) hx3
  have hc3 : (634356859/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2574859517/5000000000) := cos_encl2 _ (1059/1024) (isub (634356859/1250000000) (2574859517/5000000000) (imul_nn (5112262739/10000000000) (5112311167/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-37407867/10000000000) (37407867/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4286049831/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1077085557/1250000000) := sin_encl2 _ (1059/1024) (iadd (4286049831/5000000000) (1077085557/1250000000) (imul_nn (8594351353/10000000000) (1718886553/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-22251691/10000000000) (22251691/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2880102017/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2973192539/10000000000) := imul_nn (2880102017/10000000000) (2973192539/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (608109053/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2487423271/5000000000) := imul_nn (608109053/1250000000) (2487423271/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4606590889/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2325593473/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4547503077/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2320905829/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (681391/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (687185/524288) := imul_nn (681391/524288) (687185/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2673/2048) (2897/524288) (by norm_num) hx4
  have hc4 : (514344577/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2678399071/10000000000) := cos_encl2 _ (2673/2048) (isub (514344577/2000000000) (2678399071/10000000000) (imul_nn (131252047/500000000) (328135127/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-10663611/2000000000) (10663611/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4817322729/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2415950751/2500000000) := sin_encl2 _ (2673/2048) (iadd (4817322729/5000000000) (2415950751/2500000000) (imul_nn (9649150577/10000000000) (1929859577/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-14505119/10000000000) (14505119/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1258307711/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (267839971/2000000000) := imul_nn (1258307711/10000000000) (267839971/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4714096041/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (966380531/2000000000) := imul_nn (4714096041/10000000000) (966380531/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (19684671267/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19943947639/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2761820439/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14115525971/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1582141/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1595331/1048576) := imul_nn (1582141/1048576) (1595331/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3103/2048) (6595/1048576) (by norm_num) hx5
  have hc5 : (493500309/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (7738827/125000000) := cos_encl2 _ (3103/2048) (isub (493500309/10000000000) (7738827/125000000) (imul_nn (139074433/2500000000) (556308737/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-62797423/10000000000) (62797423/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4990408831/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9988012933/10000000000) := sin_encl2 _ (3103/2048) (iadd (4990408831/5000000000) (9988012933/10000000000) (imul_nn (2496079139/2500000000) (9984514039/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-1749447/5000000000) (1749447/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (43043827/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (346091/12500000) := imul_nn (43043827/2000000000) (346091/12500000) hp5 hc5 (by norm_num)
  have hi5 : (4352708411/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4466776909/10000000000) := imul_nn (4352708411/10000000000) (4466776909/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (9949945201/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (20220820439/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9080905303/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (116139393/62500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1761371/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1776549/1048576) := imul_nn (1761371/1048576) (1776549/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3455/2048) (7589/1048576) (by norm_num) hx6
  have hc6 : (-38482057/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-543811577/5000000000) := cos_encl2 _ (3455/2048) (isub (-38482057/312500000) (-543811577/5000000000) (imul_py (-579769837/5000000000) (-144938663/1250000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-1437723/200000000) (1437723/200000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1984778731/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4970468989/5000000000) := sin_encl2 _ (3455/2048) (iadd (1984778731/2000000000) (4970468989/5000000000) (imul_nn (2483071437/2500000000) (1986509177/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-8392093/10000000000) (8392093/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-502727653/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-107940411/2500000000) := imul_px (-502727653/10000000000) (-107940411/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (393955997/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1014593067/2500000000) := imul_nn (393955997/1000000000) (1014593067/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (19397162749/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3957811759/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1381335661/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5660168787/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1912907/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1929141/1048576) := imul_nn (1912907/1048576) (1929141/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (469/256) (8117/1048576) (by norm_num) hx7
  have hc7 : (-2657521099/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2507876977/10000000000) := cos_encl2 _ (469/256) (isub (-2657521099/10000000000) (-2507876977/10000000000) (imul_py (-258273773/1000000000) (-1291330173/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-74783369/10000000000) (74783369/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9640435309/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9680710573/10000000000) := sin_encl2 _ (469/256) (iadd (9640435309/10000000000) (9680710573/10000000000) (imul_nn (1207553527/1250000000) (4830358833/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-19992907/10000000000) (19992907/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-502224471/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-919501397/10000000000) := imul_px (-502224471/5000000000) (-919501397/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (883655161/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3658966053/10000000000) := imul_nn (883655161/2500000000) (3658966053/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (18392713807/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9434778699/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1281799561/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26299641201/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2044007/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2061209/1048576) := imul_nn (2044007/1048576) (2061209/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4009/2048) (8601/1048576) (by norm_num) hx8
  have hc8 : (-76950487/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1847730801/5000000000) := cos_encl2 _ (4009/2048) (isub (-76950487/200000000) (-1847730801/5000000000) (imul_py (-58930569/156250000) (-117857173/312500000) pt18.1 hd8.1 (by norm_num)) (imul_px (-37983967/5000000000) (37983967/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (115378137/125000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9292435309/10000000000) := sin_encl2 _ (4009/2048) (iadd (115378137/125000000) (9292435309/10000000000) (imul_nn (9261187351/10000000000) (4630749459/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-30936391/10000000000) (30936391/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-136030583/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-79048341/625000000) := imul_px (-136030583/1000000000) (-79048341/625000000) hp8 hc8 (by norm_num)
  have hi8 : (631811539/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3285373339/10000000000) := imul_nn (631811539/2000000000) (3285373339/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (17032407977/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8802391971/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5759009783/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1479250727/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-8802391971/10000000000) (-8250072613/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (26995358357/10000000000) (13983542029/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-136030583/125000000) (-79048341/78125000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (3655259873/5000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9598823797/10000000000) := iadd (3655259873/5000000000) (9598823797/10000000000) (iadd (9096483193/5000000000) (3943402289/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7983941239/5000000000) (16642022321/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-1479250727/1000000000) (-6973800909/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (631811539/250000000) (3285373339/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (227031099/625000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (6162068031/10000000000) := isub (227031099/625000000) (6162068031/10000000000) (isub (3739435537/1250000000) (31434529591/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3655259873/5000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (227031099/625000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (1/2) (33/64) (121/128) (1482911/4194304) (3655259873/5000000000) (227031099/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (121/128) ≤ t) (h4 : t ≤ (61/64)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (121/128) ≤ t ∧ t ≤ (61/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (171645/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (173187/262144) := imul_nn (171645/262144) (173187/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1347/2048) (771/262144) (by norm_num) hx2
  have hc2 : (7895898693/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7931891787/10000000000) := cos_encl2 _ (1347/2048) (isub (7895898693/10000000000) (7931891787/10000000000) (imul_nn (2532441/3200000) (1582782471/2000000000) pt21.1 hd2.1 (by norm_num)) (imul_px (-2247429/1250000000) (2247429/1250000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (761224709/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6136375829/10000000000) := sin_encl2 _ (1347/2048) (iadd (761224709/1250000000) (6136375829/10000000000) (imul_nn (611307353/1000000000) (6113099971/10000000000) pt21.2 hd2.1 (by norm_num)) (imul_px (-11637929/5000000000) (11637929/5000000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1380774977/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5608695793/10000000000) := imul_nn (1380774977/2500000000) (5608695793/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (532468853/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (67798031/156250000) := imul_nn (532468853/1250000000) (67798031/156250000) hp2 hs2 (by norm_num)
  have hS2 : (3880774977/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15608695793/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (532468853/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (67798031/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1088979/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1098285/1048576) := imul_nn (1088979/1048576) (1098285/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (267/256) (4653/1048576) (by norm_num) hx3
  have hc3 : (4998192841/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1268728231/2500000000) := cos_encl2 _ (267/256) (isub (4998192841/10000000000) (1268728231/2500000000) (imul_nn (629566011/1250000000) (5036577677/10000000000) pt22.1 hd3.1 (by norm_num)) (imul_px (-38335247/10000000000) (38335247/10000000000) pt22.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8616598059/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4330691103/5000000000) := sin_encl2 _ (267/256) (iadd (8616598059/10000000000) (4330691103/5000000000) (imul_nn (2159736901/2500000000) (8639032661/10000000000) pt22.2 hd3.1 (by norm_num)) (imul_px (-4469909/2000000000) (4469909/2000000000) pt22.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2836594473/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1465001599/5000000000) := imul_nn (2836594473/10000000000) (1465001599/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4890126333/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (625081601/1250000000) := imul_nn (4890126333/10000000000) (625081601/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (18359694381/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18538698991/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9149877157/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1167465849/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1374139/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1385541/1048576) := imul_nn (1374139/1048576) (1385541/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2695/2048) (5701/1048576) (by norm_num) hx4
  have hc4 : (246862719/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (321736189/1250000000) := cos_encl2 _ (2695/2048) (isub (246862719/1000000000) (321736189/1250000000) (imul_nn (1260619859/5000000000) (315159623/1250000000) pt23.1 hd4.1 (by norm_num)) (imul_px (-3288283/625000000) (3288283/625000000) pt23.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2415772193/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4845323823/5000000000) := sin_encl2 _ (2695/2048) (iadd (2415772193/2500000000) (4845323823/5000000000) (imul_nn (1209599587/1250000000) (4838469861/5000000000) pt23.2 hd4.1 (by norm_num)) (imul_px (-3426981/2500000000) (3426981/2500000000) pt23.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (603932221/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1286945063/10000000000) := imul_nn (603932221/5000000000) (1286945063/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2364006477/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4845324979/10000000000) := imul_nn (2364006477/5000000000) (4845324979/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (19567558823/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9912822027/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13877890111/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14185051771/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (797663/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (804385/524288) := imul_nn (797663/524288) (804385/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3129/2048) (3361/524288) (by norm_num) hx5
  have hc5 : (365455129/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (30847351/625000000) := cos_encl2 _ (3129/2048) (isub (365455129/10000000000) (30847351/625000000) (imul_nn (429501959/10000000000) (214755393/5000000000) pt24.1 hd5.1 (by norm_num)) (imul_px (-6404683/1000000000) (6404683/1000000000) pt24.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4993906527/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9993525189/10000000000) := sin_encl2 _ (3129/2048) (iadd (4993906527/5000000000) (9993525189/10000000000) (imul_nn (2497641619/2500000000) (9990771767/10000000000) pt24.2 hd5.1 (by norm_num)) (imul_px (-1376711/5000000000) (1376711/5000000000) pt24.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (31875537/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (110362881/5000000000) := imul_nn (31875537/2000000000) (110362881/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4355759153/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (893848413/2000000000) := imul_nn (4355759153/10000000000) (893848413/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (4931734127/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2505796227/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1139603079/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4663573459/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (221983/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (223841/131072) := imul_nn (221983/131072) (223841/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3483/2048) (929/131072) (by norm_num) hx6
  have hc6 : (-341375911/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1224911023/10000000000) := cos_encl2 _ (3483/2048) (isub (-341375911/2500000000) (-1224911023/10000000000) (imul_py (-1295223601/10000000000) (-647595533/5000000000) pt25.1 hd6.1 (by norm_num)) (imul_px (-70280043/10000000000) (70280043/10000000000) pt25.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1238291973/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4962472591/5000000000) := sin_encl2 _ (3483/2048) (iadd (1238291973/1250000000) (4962472591/5000000000) (imul_nn (9915515951/10000000000) (1983153003/2000000000) pt25.2 hd6.1 (by norm_num)) (imul_nx (-9180167/10000000000) (9180167/10000000000) pt25.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-69683089/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-121565451/2500000000) := imul_px (-69683089/1250000000) (-121565451/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (786517979/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (810368647/2000000000) := imul_nn (786517979/2000000000) (810368647/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (4792367949/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4890027003/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22166239159/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22706137071/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (120553/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (121559/65536) := imul_nn (120553/65536) (121559/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3783/2048) (503/65536) (by norm_num) hx7
  have hc7 : (-2802506961/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-530949669/2000000000) := cos_encl2 _ (3783/2048) (isub (-2802506961/10000000000) (-530949669/2000000000) (imul_py (-2728667839/10000000000) (-2728587467/10000000000) pt26.1 hd7.1 (by norm_num)) (imul_px (-36919561/5000000000) (36919561/5000000000) pt26.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2399822979/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1928292253/2000000000) := sin_encl2 _ (3783/2048) (iadd (2399822979/2500000000) (1928292253/2000000000) (imul_nn (2405058727/2500000000) (9620518273/10000000000) pt26.2 hd7.1 (by norm_num)) (imul_nx (-1308937/625000000) (1308937/625000000) pt26.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1059248467/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-973351099/10000000000) := imul_px (-1059248467/10000000000) (-973351099/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3519535611/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3644131203/10000000000) := imul_nn (3519535611/10000000000) (3644131203/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (18110223329/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (18586756913/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2568577477/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13175134137/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (515191/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (519561/262144) := imul_nn (515191/262144) (519561/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2021/1024) (2185/262144) (by norm_num) hx8
  have hc8 : (-3996972589/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1921739101/5000000000) := cos_encl2 _ (2021/1024) (isub (-3996972589/10000000000) (-1921739101/5000000000) (imul_py (-1960146743/5000000000) (-784031461/2000000000) pt27.1 hd8.1 (by norm_num)) (imul_px (-76679103/10000000000) (76679103/10000000000) pt27.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (9166531449/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9232203199/10000000000) := sin_encl2 _ (2021/1024) (iadd (9166531449/10000000000) (9232203199/10000000000) (imul_nn (9199207541/10000000000) (9199527107/10000000000) pt27.2 hd8.1 (by norm_num)) (imul_nx (-8169023/2500000000) (8169023/2500000000) pt27.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1413143783/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1315432207/10000000000) := imul_px (-1413143783/10000000000) (-1315432207/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (3137249663/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (204004879/625000000) := imul_nn (3137249663/10000000000) (204004879/625000000) hp8 hs8 (by norm_num)
  have hS8 : (8348539773/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8635662353/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28823024433/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14807173169/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp29 rp30 h1 h2
  have hx9 : (2177545/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2195959/1048576) := imul_nn (2177545/1048576) (2195959/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4271/2048) (9207/1048576) (by norm_num) hx9
  have hc9 : (-4998758219/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1211426677/2500000000) := cos_encl2 _ (4271/2048) (isub (-4998758219/10000000000) (-1211426677/2500000000) (imul_py (-2461163669/5000000000) (-4922137589/10000000000) pt28.1 hd9.1 (by norm_num)) (imul_px (-76430881/10000000000) (76430881/10000000000) pt28.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (4330540191/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (8747856721/10000000000) := sin_encl2 _ (4271/2048) (iadd (4330540191/5000000000) (8747856721/10000000000) (imul_nn (1088037597/1250000000) (8704636327/10000000000) pt28.2 hd9.1 (by norm_num)) (imul_nx (-21610197/5000000000) (21610197/5000000000) pt28.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-333250707/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-312144467/2000000000) := imul_px (-333250707/2000000000) (-312144467/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (2789591367/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2915953631/10000000000) := imul_nn (2789591367/10000000000) (2915953631/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (15030826011/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (15710602371/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (158063079/50000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32530299969/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp32 rp33 h1 h2
  have hx10 : (2282165/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2301259/1048576) := imul_nn (2282165/1048576) (2301259/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1119/512) (9547/1048576) (by norm_num) hx10
  have hc10 : (-91280089/156250000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-227717217/400000000) := cos_encl2 _ (1119/512) (isub (-91280089/156250000) (-227717217/400000000) (imul_py (-1441886897/2500000000) (-5767308533/10000000000) pt31.1 hd10.1 (by norm_num)) (imul_px (-18594527/2500000000) (18594527/2500000000) pt31.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4058161447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4110842703/5000000000) := sin_encl2 _ (1119/512) (iadd (4058161447/5000000000) (4110842703/5000000000) (imul_nn (8168834851/10000000000) (8169173449/10000000000) pt31.2 hd10.1 (by norm_num)) (imul_nx (-52511957/10000000000) (52511957/10000000000) pt31.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1847379971/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-434160861/2500000000) := imul_px (-1847379971/10000000000) (-434160861/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (247590571/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2599926417/10000000000) := imul_nn (247590571/1000000000) (2599926417/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (329586151/250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (13973958927/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3408852151/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (17565113193/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-873372433/1250000000) (-255429267/400000000) hM hS10 (by norm_num)
  have e2 := imul_nn (32224305489/10000000000) (1339339881/400000000) hT hI10 (by norm_num)
  have e3 := icmul (-1847379971/1000000000) (-434160861/250000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (1352705263/2000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (973133091/1000000000) := iadd (1352705263/2000000000) (973133091/1000000000) (iadd (1009493041/400000000) (541955307/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6231238167/5000000000) (13318929603/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-17565113193/10000000000) (-8255813803/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (247590571/100000000) (2599926417/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (297483977/1000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (191405803/312500000) := isub (297483977/1000000000) (191405803/312500000) (isub (1448705197/500000000) (7721010699/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1352705263/2000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (297483977/1000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (1/2) (33/64) (61/64) (331589/1048576) (1352705263/2000000000) (297483977/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (15/16) ≤ t) (h4 : t ≤ (121/128)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (15/16) ≤ t ∧ t ≤ (121/128) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2 : (340497/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (343535/524288) := imul_nn (340497/524288) (343535/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (167/256) (1519/524288) (by norm_num) hx2
  have hc2 : (63432087/80000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7964219927/10000000000) := cos_encl2 _ (167/256) (isub (63432087/80000000) (7964219927/10000000000) (imul_nn (1986649681/2500000000) (3973316039/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-17587849/10000000000) (17587849/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6047456673/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6093529113/10000000000) := sin_encl2 _ (167/256) (iadd (6047456673/10000000000) (6093529113/10000000000) (imul_nn (6070480153/10000000000) (6070505633/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-575587/250000000) (575587/250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5486517067/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5570892283/10000000000) := imul_nn (5486517067/10000000000) (5570892283/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4184566621/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (852472549/2000000000) := imul_nn (4184566621/10000000000) (852472549/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15486517067/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15570892283/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4184566621/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (852472549/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp36 rp37 h1 h2
  have hx3 : (269963/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (272245/262144) := imul_nn (269963/262144) (272245/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1059/1024) (1141/262144) (by norm_num) hx3
  have hc3 : (634356859/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2574859517/5000000000) := cos_encl2 _ (1059/1024) (isub (634356859/1250000000) (2574859517/5000000000) (imul_nn (5112262739/10000000000) (5112311167/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-37407867/10000000000) (37407867/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4286049831/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1077085557/1250000000) := sin_encl2 _ (1059/1024) (iadd (4286049831/5000000000) (1077085557/1250000000) (imul_nn (8594351353/10000000000) (1718886553/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-22251691/10000000000) (22251691/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2831084637/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1461295381/5000000000) := imul_nn (2831084637/10000000000) (1461295381/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2391037801/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (978035587/2000000000) := imul_nn (2391037801/5000000000) (978035587/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (2289700213/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3698696609/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8966642223/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (228813517/250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4 : (681391/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (687185/524288) := imul_nn (681391/524288) (687185/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2673/2048) (2897/524288) (by norm_num) hx4
  have hc4 : (514344577/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2678399071/10000000000) := cos_encl2 _ (2673/2048) (isub (514344577/2000000000) (2678399071/10000000000) (imul_nn (131252047/500000000) (328135127/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-10663611/2000000000) (10663611/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4817322729/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2415950751/2500000000) := sin_encl2 _ (2673/2048) (iadd (4817322729/5000000000) (2415950751/2500000000) (imul_nn (9649150577/10000000000) (1929859577/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-14505119/10000000000) (14505119/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (615672373/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (655251831/5000000000) := imul_nn (615672373/5000000000) (655251831/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (461308259/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2364182649/5000000000) := imul_nn (461308259/1000000000) (2364182649/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (390978929/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19803986707/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13579724813/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6940452989/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5 : (1582141/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1595331/1048576) := imul_nn (1582141/1048576) (1595331/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3103/2048) (6595/1048576) (by norm_num) hx5
  have hc5 : (493500309/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (7738827/125000000) := cos_encl2 _ (3103/2048) (isub (493500309/10000000000) (7738827/125000000) (imul_nn (139074433/2500000000) (556308737/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-62797423/10000000000) (62797423/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4990408831/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9988012933/10000000000) := sin_encl2 _ (3103/2048) (iadd (4990408831/5000000000) (9988012933/10000000000) (imul_nn (2496079139/2500000000) (9984514039/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-1749447/5000000000) (1749447/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (209874387/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (269996961/10000000000) := imul_nn (209874387/10000000000) (269996961/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4244613329/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4355849299/10000000000) := imul_nn (4244613329/10000000000) (4355849299/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (19758820837/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5018495917/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8912169071/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18236755277/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp42 rp43 h1 h2
  have hx6 : (1761371/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1776549/1048576) := imul_nn (1761371/1048576) (1776549/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3455/2048) (7589/1048576) (by norm_num) hx6
  have hc6 : (-38482057/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-543811577/5000000000) := cos_encl2 _ (3455/2048) (isub (-38482057/312500000) (-543811577/5000000000) (imul_py (-579769837/5000000000) (-144938663/1250000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-1437723/200000000) (1437723/200000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1984778731/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4970468989/5000000000) := sin_encl2 _ (3455/2048) (iadd (1984778731/2000000000) (4970468989/5000000000) (imul_nn (2483071437/2500000000) (1986509177/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-8392093/10000000000) (8392093/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1222121/25000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-104960393/2500000000) := imul_px (-1222121/25000000) (-104960393/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (478849579/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1973164571/5000000000) := imul_nn (478849579/1250000000) (1973164571/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (19269972437/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1228383881/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10827567387/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22183084419/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-4759987539/5000000000) (-9032799579/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (406033777/200000000) (2096994699/1000000000) hT hI6 (by norm_num)
  have e3 := icmul (-3666363/12500000) (-314881179/1250000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (1962155843/2500000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9418097979/10000000000) := iadd (1962155843/2500000000) (9418097979/10000000000) (iadd (2695428443/2500000000) (11937147411/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18065599159/10000000000) (18579306201/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-2686232879/2500000000) (-406033777/400000000) hM hI6 (by norm_num)
  have f3 := icmul (1436548737/625000000) (5919493713/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (1134617183/2500000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (253578317/400000000) := isub (1134617183/2500000000) (253578317/400000000) (isub (440881931/156250000) (29324237717/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1962155843/2500000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1134617183/2500000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (33/64) (17/32) (121/128) (3330089/8388608) (1962155843/2500000000) (1134617183/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (121/128) ≤ t) (h4 : t ≤ (61/64)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (121/128) ≤ t ∧ t ≤ (61/64) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2 : (171645/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (173187/262144) := imul_nn (171645/262144) (173187/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1347/2048) (771/262144) (by norm_num) hx2
  have hc2 : (7895898693/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7931891787/10000000000) := cos_encl2 _ (1347/2048) (isub (7895898693/10000000000) (7931891787/10000000000) (imul_nn (2532441/3200000) (1582782471/2000000000) pt21.1 hd2.1 (by norm_num)) (imul_px (-2247429/1250000000) (2247429/1250000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (761224709/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6136375829/10000000000) := sin_encl2 _ (1347/2048) (iadd (761224709/1250000000) (6136375829/10000000000) (imul_nn (611307353/1000000000) (6113099971/10000000000) pt21.2 hd2.1 (by norm_num)) (imul_px (-11637929/5000000000) (11637929/5000000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2731802467/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (173383721/312500000) := imul_nn (2731802467/5000000000) (173383721/312500000) hp2 hc2 (by norm_num)
  have hi2 : (2106932339/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (858466719/2000000000) := imul_nn (2106932339/5000000000) (858466719/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7731802467/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (485883721/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2106932339/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (858466719/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp36 rp37 h1 h2
  have hx3 : (1088979/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1098285/1048576) := imul_nn (1088979/1048576) (1098285/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (267/256) (4653/1048576) (by norm_num) hx3
  have hc3 : (4998192841/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1268728231/2500000000) := cos_encl2 _ (267/256) (isub (4998192841/10000000000) (1268728231/2500000000) (imul_nn (629566011/1250000000) (5036577677/10000000000) pt22.1 hd3.1 (by norm_num)) (imul_px (-38335247/10000000000) (38335247/10000000000) pt22.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8616598059/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4330691103/5000000000) := sin_encl2 _ (267/256) (iadd (8616598059/10000000000) (4330691103/5000000000) (imul_nn (2159736901/2500000000) (8639032661/10000000000) pt22.2 hd3.1 (by norm_num)) (imul_px (-4469909/2000000000) (4469909/2000000000) pt22.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2788317563/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (720034119/2500000000) := imul_nn (2788317563/10000000000) (720034119/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2403449853/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (983108999/2000000000) := imul_nn (2403449853/5000000000) (983108999/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (18251922497/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4607103887/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (281898887/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (920787859/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4 : (1374139/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1385541/1048576) := imul_nn (1374139/1048576) (1385541/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2695/2048) (5701/1048576) (by norm_num) hx4
  have hc4 : (246862719/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (321736189/1250000000) := cos_encl2 _ (2695/2048) (isub (246862719/1000000000) (321736189/1250000000) (imul_nn (1260619859/5000000000) (315159623/1250000000) pt23.1 hd4.1 (by norm_num)) (imul_px (-3288283/625000000) (3288283/625000000) pt23.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2415772193/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4845323823/5000000000) := sin_encl2 _ (2695/2048) (iadd (2415772193/2500000000) (4845323823/5000000000) (imul_nn (1209599587/1250000000) (4838469861/5000000000) pt23.2 hd4.1 (by norm_num)) (imul_px (-3426981/2500000000) (3426981/2500000000) pt23.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (590991187/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1259368579/10000000000) := imul_nn (590991187/5000000000) (1259368579/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4626701291/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4741500011/10000000000) := imul_nn (4626701291/10000000000) (4741500011/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (19433904871/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19687784127/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (545898627/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13949378601/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5 : (797663/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (804385/524288) := imul_nn (797663/524288) (804385/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3129/2048) (3361/524288) (by norm_num) hx5
  have hc5 : (365455129/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (30847351/625000000) := cos_encl2 _ (3129/2048) (isub (365455129/10000000000) (30847351/625000000) (imul_nn (429501959/10000000000) (214755393/5000000000) pt24.1 hd5.1 (by norm_num)) (imul_px (-6404683/1000000000) (6404683/1000000000) pt24.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4993906527/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9993525189/10000000000) := sin_encl2 _ (3129/2048) (iadd (4993906527/5000000000) (9993525189/10000000000) (imul_nn (2497641619/2500000000) (9990771767/10000000000) pt24.2 hd5.1 (by norm_num)) (imul_px (-1376711/5000000000) (1376711/5000000000) pt24.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (77709851/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (8609771/400000000) := imul_nn (77709851/5000000000) (8609771/400000000) hp5 hc5 (by norm_num)
  have hi5 : (4247588309/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4358253237/10000000000) := imul_nn (4247588309/10000000000) (4358253237/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (19589324573/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9951514201/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (559220437/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9153815919/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp42 rp43 h1 h2
  have hx6 : (221983/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (223841/131072) := imul_nn (221983/131072) (223841/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3483/2048) (929/131072) (by norm_num) hx6
  have hc6 : (-341375911/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1224911023/10000000000) := cos_encl2 _ (3483/2048) (isub (-341375911/2500000000) (-1224911023/10000000000) (imul_py (-1295223601/10000000000) (-647595533/5000000000) pt25.1 hd6.1 (by norm_num)) (imul_px (-70280043/10000000000) (70280043/10000000000) pt25.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1238291973/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4962472591/5000000000) := sin_encl2 _ (3483/2048) (iadd (1238291973/1250000000) (4962472591/5000000000) (imul_nn (9915515951/10000000000) (1983153003/2000000000) pt25.2 hd6.1 (by norm_num)) (imul_nx (-9180167/10000000000) (9180167/10000000000) pt25.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-542074283/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-118209273/2500000000) := imul_px (-542074283/10000000000) (-118209273/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (1912009493/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1969990181/5000000000) := imul_nn (1912009493/5000000000) (1969990181/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1904725029/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1943019131/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2171907297/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (111238061/50000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-2352874729/2500000000) (-8928398573/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (10265655583/5000000000) (21204755379/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-1626222849/5000000000) (-354627819/1250000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (983420819/1250000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (4719667127/5000000000) := iadd (983420819/1250000000) (4719667127/5000000000) (iadd (44479249/40000000) (6138178403/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18005603789/10000000000) (18519401093/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-269404679/250000000) (-5090407727/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (5736028479/2500000000) (5909970543/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4546537071/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6351474337/10000000000) := isub (4546537071/10000000000) (6351474337/10000000000) (isub (28186419243/10000000000) (29295588253/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (983420819/1250000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4546537071/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (33/64) (17/32) (61/64) (3330089/8388608) (983420819/1250000000) (4546537071/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (61/64) ≤ t) (h4 : t ≤ (123/128)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (61/64) ≤ t ∧ t ≤ (123/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp45 rp46 h1 h2
  have hx2 : (692747/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (698869/1048576) := imul_nn (692747/1048576) (698869/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1359/2048) (3061/1048576) (by norm_num) hx2
  have hc2 : (3929971897/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3947969083/5000000000) := cos_encl2 _ (1359/2048) (isub (3929971897/5000000000) (3947969083/5000000000) (imul_nn (1969481049/2500000000) (1969489441/2500000000) pt44.1 hd2.1 (by norm_num)) (imul_px (-8990201/5000000000) (8990201/5000000000) pt44.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (613634179/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (309118133/500000000) := sin_encl2 _ (1359/2048) (iadd (613634179/1000000000) (309118133/500000000) (imul_nn (3079669551/5000000000) (1539841337/2500000000) pt44.2 hd2.1 (by norm_num)) (imul_px (-359333/156250000) (359333/156250000) pt44.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1381950723/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2791636369/5000000000) := imul_nn (1381950723/2500000000) (2791636369/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2157807281/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (546448949/1250000000) := imul_nn (2157807281/5000000000) (546448949/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3881950723/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7791636369/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2157807281/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (546448949/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp48 rp49 h1 h2
  have hx3 : (274423/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (276745/262144) := imul_nn (274423/262144) (276745/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2153/2048) (1161/262144) (by norm_num) hx3
  have hc3 : (985240127/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5003139201/10000000000) := cos_encl2 _ (2153/2048) (isub (985240127/2000000000) (5003139201/10000000000) (imul_nn (1241161393/2500000000) (620586783/1250000000) pt47.1 hd3.1 (by norm_num)) (imul_px (-38444937/10000000000) (38444937/10000000000) pt47.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2164617249/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8702530039/10000000000) := sin_encl2 _ (2153/2048) (iadd (2164617249/2500000000) (8702530039/10000000000) (imul_nn (173609139/200000000) (1736108417/2000000000) pt47.2 hd3.1 (by norm_num)) (imul_px (-10993977/5000000000) (10993977/5000000000) pt47.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2819836099/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (22566911/78125000) := imul_nn (2819836099/10000000000) (22566911/78125000) hp3 hc3 (by norm_num)
  have hi3 : (4956246253/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5024409527/10000000000) := imul_nn (4956246253/10000000000) (5024409527/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (18347638991/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9235918673/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1854372163/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9396001119/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp51 rp52 h1 h2
  have hx4 : (1385355/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1396853/1048576) := imul_nn (1385355/1048576) (1396853/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2717/2048) (5749/1048576) (by norm_num) hx4
  have hc4 : (2363944749/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (77199467/312500000) := cos_encl2 _ (2717/2048) (isub (2363944749/10000000000) (77199467/312500000) (imul_nn (2417145681/10000000000) (604295503/2500000000) pt50.1 hd4.1 (by norm_num)) (imul_px (-13300233/2500000000) (13300233/2500000000) pt50.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9690066439/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2429179381/2500000000) := sin_encl2 _ (2717/2048) (iadd (9690066439/10000000000) (2429179381/2500000000) (imul_nn (485165953/500000000) (9703464903/10000000000) pt50.2 hd4.1 (by norm_num)) (imul_px (-13252621/10000000000) (13252621/10000000000) pt50.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (584619949/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1235191767/10000000000) := imul_nn (584619949/5000000000) (1235191767/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (958568283/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4858359921/10000000000) := imul_nn (958568283/2000000000) (4858359921/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (19516878889/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19707029113/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1406470223/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (178179513/125000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp54 rp55 h1 h2
  have hx5 : (25125/16384) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (25339/16384) := imul_nn (25125/16384) (25339/16384) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1577/1024) (107/16384) (by norm_num) hx5
  have hc5 : (121120431/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4660011/125000000) := cos_encl2 _ (1577/1024) (isub (121120431/5000000000) (4660011/125000000) (imul_nn (307517591/10000000000) (307524151/10000000000) pt53.1 hd5.1 (by norm_num)) (imul_px (-65276729/10000000000) (65276729/10000000000) pt53.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1998609761/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4998639347/5000000000) := sin_encl2 _ (1577/1024) (iadd (1998609761/2000000000) (4998639347/5000000000) (imul_nn (2498764293/2500000000) (9995270327/10000000000) pt53.2 hd5.1 (by norm_num)) (imul_px (-2008367/10000000000) (2008367/10000000000) pt53.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (427919/40000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (166721687/10000000000) := imul_nn (427919/40000000) (166721687/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4413185529/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (894184137/2000000000) := imul_nn (4413185529/10000000000) (894184137/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (19623858639/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (49684377/25000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18477887759/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (749011269/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp57 rp58 h1 h2
  have hx6 : (1790727/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1805561/1048576) := imul_nn (1790727/1048576) (1805561/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (439/256) (7417/1048576) (by norm_num) hx6
  have hc6 : (-1505499279/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-170682561/1250000000) := cos_encl2 _ (439/256) (isub (-1505499279/10000000000) (-170682561/1250000000) (imul_py (-17943723/125000000) (-1435461927/10000000000) pt56.1 hd6.1 (by norm_num)) (imul_px (-70001439/10000000000) (70001439/10000000000) pt56.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9886029541/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (396263393/400000000) := sin_encl2 _ (439/256) (iadd (9886029541/10000000000) (396263393/400000000) (imul_nn (1979236679/2000000000) (9896430971/10000000000) pt56.2 hd6.1 (by norm_num)) (imul_nx (-5076927/5000000000) (5076927/5000000000) pt56.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-614617709/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-137424459/2500000000) := imul_px (-614617709/10000000000) (-137424459/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3979850823/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (15798233/39062500) := imul_nn (3979850823/10000000000) (15798233/39062500) hp6 hs6 (by norm_num)
  have hS6 : (1900924093/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4831013241/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11228869291/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22769629373/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp60 rp61 h1 h2
  have hx7 : (1944789/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1960747/1048576) := imul_nn (1944789/1048576) (1960747/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1907/1024) (7979/1048576) (by norm_num) hx7
  have hc7 : (-2946856161/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1400503083/5000000000) := cos_encl2 _ (1907/1024) (isub (-2946856161/10000000000) (-1400503083/5000000000) (imul_py (-2873972767/10000000000) (-71847239/250000000) pt59.1 hd7.1 (by norm_num)) (imul_px (-36441697/5000000000) (36441697/5000000000) pt59.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9555968251/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9599983781/10000000000) := sin_encl2 _ (1907/1024) (iadd (9555968251/10000000000) (9599983781/10000000000) (imul_nn (4788918683/5000000000) (4789057333/5000000000) pt59.2 hd7.1 (by norm_num)) (imul_nx (-4373823/2000000000) (4373823/2000000000) pt59.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1113807357/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1042707659/10000000000) := imul_px (-1113807357/10000000000) (-1042707659/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1778661077/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1814227091/5000000000) := imul_nn (1778661077/5000000000) (1814227091/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (17895433573/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3656269061/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (101621331/39062500) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5279616711/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-9140672653/10000000000) (-8807908711/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (6198901191/2500000000) (25366908417/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-7796651499/10000000000) (-7298953613/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (1964570153/2500000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (9260046093/10000000000) := iadd (1964570153/2500000000) (9260046093/10000000000) (iadd (15654932111/10000000000) (8279499853/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4264146281/2500000000) (3513446051/2000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-6599520889/5000000000) (-6402143853/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (12450627539/5000000000) (12699589637/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (1115423389/2500000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (1173003391/2000000000) := isub (1115423389/2500000000) (1173003391/2000000000) (isub (2986087283/1000000000) (30766272033/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1964570153/2500000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1115423389/2500000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (1/2) (65/128) (123/128) (3170597/8388608) (1964570153/2500000000) (1115423389/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (61/64) ≤ t) (h4 : t ≤ (123/128)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (61/64) ≤ t ∧ t ≤ (123/128) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp62 rp63 h1 h2
  have hx2 : (692747/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (698869/1048576) := imul_nn (692747/1048576) (698869/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1359/2048) (3061/1048576) (by norm_num) hx2
  have hc2 : (3929971897/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3947969083/5000000000) := cos_encl2 _ (1359/2048) (isub (3929971897/5000000000) (3947969083/5000000000) (imul_nn (1969481049/2500000000) (1969489441/2500000000) pt44.1 hd2.1 (by norm_num)) (imul_px (-8990201/5000000000) (8990201/5000000000) pt44.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (613634179/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (309118133/500000000) := sin_encl2 _ (1359/2048) (iadd (613634179/1000000000) (309118133/500000000) (imul_nn (3079669551/5000000000) (1539841337/2500000000) pt44.2 hd2.1 (by norm_num)) (imul_px (-359333/156250000) (359333/156250000) pt44.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2748974913/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (111062393/200000000) := imul_nn (2748974913/5000000000) (111062393/200000000) hp2 hc2 (by norm_num)
  have hi2 : (858461591/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1086995581/2500000000) := imul_nn (858461591/2000000000) (1086995581/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (7748974913/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (311062393/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (858461591/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1086995581/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp64 rp65 h1 h2
  have hx3 : (274423/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (276745/262144) := imul_nn (274423/262144) (276745/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2153/2048) (1161/262144) (by norm_num) hx3
  have hc3 : (985240127/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5003139201/10000000000) := cos_encl2 _ (2153/2048) (isub (985240127/2000000000) (5003139201/10000000000) (imul_nn (1241161393/2500000000) (620586783/1250000000) pt47.1 hd3.1 (by norm_num)) (imul_px (-38444937/10000000000) (38444937/10000000000) pt47.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2164617249/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8702530039/10000000000) := sin_encl2 _ (2153/2048) (iadd (2164617249/2500000000) (8702530039/10000000000) (imul_nn (173609139/200000000) (1736108417/2000000000) pt47.2 hd3.1 (by norm_num)) (imul_px (-10993977/5000000000) (10993977/5000000000) pt47.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2795737167/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1431939229/5000000000) := imul_nn (2795737167/10000000000) (1431939229/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (614236137/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2490735047/5000000000) := imul_nn (614236137/1250000000) (2490735047/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (18293686993/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4604249527/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9206197051/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4664726209/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp66 rp67 h1 h2
  have hx4 : (1385355/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1396853/1048576) := imul_nn (1385355/1048576) (1396853/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2717/2048) (5749/1048576) (by norm_num) hx4
  have hc4 : (2363944749/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (77199467/312500000) := cos_encl2 _ (2717/2048) (isub (2363944749/10000000000) (77199467/312500000) (imul_nn (2417145681/10000000000) (604295503/2500000000) pt50.1 hd4.1 (by norm_num)) (imul_px (-13300233/2500000000) (13300233/2500000000) pt50.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9690066439/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2429179381/2500000000) := sin_encl2 _ (2717/2048) (iadd (9690066439/10000000000) (2429179381/2500000000) (imul_nn (485165953/500000000) (9703464903/10000000000) pt50.2 hd4.1 (by norm_num)) (imul_px (-13252621/10000000000) (13252621/10000000000) pt50.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1156644801/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (305471611/2500000000) := imul_nn (1156644801/10000000000) (305471611/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (948242549/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4806026309/10000000000) := imul_nn (948242549/2000000000) (4806026309/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9725165897/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2454860569/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3486852449/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14135478727/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp68 rp69 h1 h2
  have hx5 : (25125/16384) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (25339/16384) := imul_nn (25125/16384) (25339/16384) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1577/1024) (107/16384) (by norm_num) hx5
  have hc5 : (121120431/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4660011/125000000) := cos_encl2 _ (1577/1024) (isub (121120431/5000000000) (4660011/125000000) (imul_nn (307517591/10000000000) (307524151/10000000000) pt53.1 hd5.1 (by norm_num)) (imul_px (-65276729/10000000000) (65276729/10000000000) pt53.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1998609761/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4998639347/5000000000) := sin_encl2 _ (1577/1024) (iadd (1998609761/2000000000) (4998639347/5000000000) (imul_nn (2498764293/2500000000) (9995270327/10000000000) pt53.2 hd5.1 (by norm_num)) (imul_px (-2008367/10000000000) (2008367/10000000000) pt53.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (105643031/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (329277/20000000) := imul_nn (105643031/10000000000) (329277/20000000) hp5 hc5 (by norm_num)
  have hi5 : (4358042503/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4415056537/10000000000) := imul_nn (4358042503/10000000000) (4415056537/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (782238993/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4950880763/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18305452299/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (579704227/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp70 rp71 h1 h2
  have hx6 : (1790727/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1805561/1048576) := imul_nn (1790727/1048576) (1805561/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (439/256) (7417/1048576) (by norm_num) hx6
  have hc6 : (-1505499279/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-170682561/1250000000) := cos_encl2 _ (439/256) (isub (-1505499279/10000000000) (-170682561/1250000000) (imul_py (-17943723/125000000) (-1435461927/10000000000) pt56.1 hd6.1 (by norm_num)) (imul_px (-70001439/10000000000) (70001439/10000000000) pt56.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9886029541/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (396263393/400000000) := sin_encl2 _ (439/256) (iadd (9886029541/10000000000) (396263393/400000000) (imul_nn (1979236679/2000000000) (9896430971/10000000000) pt56.2 hd6.1 (by norm_num)) (imul_nx (-5076927/5000000000) (5076927/5000000000) pt56.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-606074153/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-542056743/10000000000) := imul_px (-606074153/10000000000) (-542056743/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3924528779/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3988128783/10000000000) := imul_nn (3924528779/10000000000) (3988128783/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (148046099/78125000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (19261466309/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11114990539/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22538664047/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-9480252949/10000000000) (-4589429069/5000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (10593975357/5000000000) (21658247483/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-1818222459/5000000000) (-1626170229/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (8071252847/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9227048887/10000000000) := iadd (8071252847/10000000000) (9227048887/10000000000) (iadd (2341539553/2000000000) (2495877869/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9030812039/5000000000) (9254532641/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-11093248711/10000000000) (-2691911771/2500000000) hM hI6 (by norm_num)
  have f3 := icmul (11773586337/5000000000) (11964386349/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (153140577/312500000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6055141319/10000000000) := isub (153140577/312500000) (6055141319/10000000000) (isub (14414635581/5000000000) (29602313993/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (8071252847/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (153140577/312500000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (65/128) (33/64) (123/128) (6754063/16777216) (8071252847/10000000000) (153140577/312500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (123/128) ≤ t) (h4 : t ≤ (31/32)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (123/128) ≤ t ∧ t ≤ (31/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp45 rp46 h1 h2
  have hx2 : (349213/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (352227/524288) := imul_nn (349213/524288) (352227/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (685/1024) (1507/524288) (by norm_num) hx2
  have hc2 : (7826903661/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7862587451/10000000000) := cos_encl2 _ (685/1024) (isub (7826903661/10000000000) (7862587451/10000000000) (imul_nn (980591169/1250000000) (49029761/62500000) pt72.1 hd2.1 (by norm_num)) (imul_px (-17825691/10000000000) (17825691/10000000000) pt72.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3089507573/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1556034583/2500000000) := sin_encl2 _ (685/1024) (iadd (3089507573/5000000000) (1556034583/2500000000) (imul_nn (6201563929/10000000000) (6201589549/10000000000) pt72.2 hd2.1 (by norm_num)) (imul_px (-22548783/10000000000) (22548783/10000000000) pt72.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (688070771/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (694961277/1250000000) := imul_nn (688070771/1250000000) (694961277/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (2172813107/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (220056573/500000000) := imul_nn (2172813107/5000000000) (220056573/500000000) hp2 hs2 (by norm_num)
  have hS2 : (1938070771/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1944961277/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2172813107/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (220056573/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp48 rp49 h1 h2
  have hx3 : (1106979/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1116125/1048576) := imul_nn (1106979/1048576) (1116125/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2171/2048) (4573/1048576) (by norm_num) hx3
  have hc3 : (4850117173/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4926255669/10000000000) := cos_encl2 _ (2171/2048) (isub (4850117173/10000000000) (4926255669/10000000000) (imul_nn (4888163177/10000000000) (977641933/2000000000) pt73.1 hd3.1 (by norm_num)) (imul_px (-9511501/2500000000) (9511501/2500000000) pt73.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (67987813/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4372579743/5000000000) := sin_encl2 _ (2171/2048) (iadd (67987813/78125000) (4372579743/5000000000) (imul_nn (8723758293/10000000000) (8723841257/10000000000) pt73.2 hd3.1 (by norm_num)) (imul_px (-21318229/10000000000) (21318229/10000000000) pt73.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (694071177/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2844175867/10000000000) := imul_nn (694071177/2500000000) (2844175867/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4981415997/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5049021657/10000000000) := imul_nn (4981415997/10000000000) (5049021657/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4570212719/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18403866083/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9327042211/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9450153117/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp51 rp52 h1 h2
  have hx4 : (1396527/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1408209/1048576) := imul_nn (1396527/1048576) (1408209/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2739/2048) (5841/1048576) (by norm_num) hx4
  have hc4 : (141161151/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (295875241/1250000000) := cos_encl2 _ (2739/2048) (isub (141161151/625000000) (295875241/1250000000) (imul_nn (231277223/1000000000) (1156404057/5000000000) pt74.1 hd4.1 (by norm_num)) (imul_px (-27096907/5000000000) (27096907/5000000000) pt74.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2428959033/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4870876831/5000000000) := sin_encl2 _ (2739/2048) (iadd (2428959033/2500000000) (4870876831/5000000000) (imul_nn (4864359713/5000000000) (304027199/312500000) pt74.2 hd4.1 (by norm_num)) (imul_px (-6441647/5000000000) (6441647/5000000000) pt74.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (558562123/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1183501247/10000000000) := imul_nn (558562123/5000000000) (1183501247/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4805587463/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4870877993/10000000000) := imul_nn (4805587463/10000000000) (4870877993/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9698987561/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1958736733/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7066314837/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1432103111/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp54 rp55 h1 h2
  have hx5 : (25335/16384) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (25545/16384) := imul_nn (25335/16384) (25545/16384) hT hL5 (by norm_num)
  have hd5 := dtrig _ (795/512) (105/16384) (by norm_num) hx5
  have hc5 : (116529527/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (244686159/10000000000) := cos_encl2 _ (795/512) (isub (116529527/10000000000) (244686159/10000000000) (imul_nn (45151497/2500000000) (90304849/5000000000) pt75.1 hd5.1 (by norm_num)) (imul_px (-64076461/10000000000) (64076461/10000000000) pt75.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9997006077/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4999763173/5000000000) := sin_encl2 _ (795/512) (iadd (9997006077/10000000000) (4999763173/5000000000) (imul_nn (9998163549/10000000000) (4999184437/5000000000) pt75.2 hd5.1 (by norm_num)) (imul_px (-36171/312500000) (36171/312500000) pt75.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (25731207/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (5471351/500000000) := imul_nn (25731207/5000000000) (5471351/500000000) hp5 hc5 (by norm_num)
  have hi5 : (2207466581/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (894385173/2000000000) := imul_nn (2207466581/5000000000) (894385173/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (607794923/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (393935887/200000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4636890709/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (751718279/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp57 rp58 h1 h2
  have hx6 : (1805405/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1820579/1048576) := imul_nn (1805405/1048576) (1820579/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3541/2048) (7587/1048576) (by norm_num) hx6
  have hc6 : (-1646935897/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-300798273/2000000000) := cos_encl2 _ (3541/2048) (isub (-1646935897/10000000000) (-300798273/2000000000) (imul_py (-393871063/2500000000) (-157544301/1000000000) pt76.1 hd6.1 (by norm_num)) (imul_px (-14290329/2000000000) (14290329/2000000000) pt76.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (986345467/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1977302417/2000000000) := sin_encl2 _ (3541/2048) (iadd (986345467/1000000000) (1977302417/2000000000) (imul_nn (9874854129/10000000000) (4937556313/5000000000) pt76.2 hd6.1 (by norm_num)) (imul_nx (-11399459/10000000000) (11399459/10000000000) pt76.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-336179493/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-302733329/5000000000) := imul_px (-336179493/5000000000) (-302733329/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (124086337/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4036152983/10000000000) := imul_nn (124086337/312500000) (4036152983/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (375541571/200000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4772831923/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1125916281/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11414554979/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp60 rp61 h1 h2
  have hx7 : (61269/32768) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (61771/32768) := imul_nn (61269/32768) (61771/32768) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3845/2048) (251/32768) (by norm_num) hx7
  have hc7 : (-3091645121/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-736376191/2500000000) := cos_encl2 _ (3845/2048) (isub (-3091645121/10000000000) (-736376191/2500000000) (imul_py (-1509309611/5000000000) (-3018530663/10000000000) pt77.1 hd7.1 (by norm_num)) (imul_px (-73025899/10000000000) (73025899/10000000000) pt77.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1902022903/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4778319459/5000000000) := sin_encl2 _ (3845/2048) (iadd (1902022903/2000000000) (4778319459/5000000000) (imul_nn (9533236873/10000000000) (119168957/125000000) pt77.2 hd7.1 (by norm_num)) (imul_nx (-11561179/5000000000) (11561179/5000000000) pt77.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1168532461/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-109649897/1000000000) := imul_px (-1168532461/10000000000) (-109649897/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (1770126279/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1806035679/5000000000) := imul_nn (1770126279/5000000000) (1806035679/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (17608546089/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8997414361/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13029289089/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6610295329/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-8997414361/10000000000) (-4333353139/5000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (25040664967/10000000000) (16009309/6250000) hT hI7 (by norm_num)
  have e3 := icmul (-8179727227/10000000000) (-767549279/1000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7863523379/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (2318173833/2500000000) := iadd (7863523379/10000000000) (2318173833/2500000000) (iadd (8021625303/5000000000) (8474094061/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16920712257/10000000000) (697299613/400000000) hT hS7 (by norm_num)
  have f2 := imul_py (-6610295329/5000000000) (-6412853223/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (12390883953/5000000000) (12642249753/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4461919197/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (5871313077/10000000000) := isub (4461919197/10000000000) (5871313077/10000000000) (isub (29746418703/10000000000) (30653080983/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7863523379/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4461919197/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (1/2) (65/128) (31/32) (3170597/8388608) (7863523379/10000000000) (4461919197/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (123/128) ≤ t) (h4 : t ≤ (31/32)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (123/128) ≤ t ∧ t ≤ (31/32) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp62 rp63 h1 h2
  have hx2 : (349213/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (352227/524288) := imul_nn (349213/524288) (352227/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (685/1024) (1507/524288) (by norm_num) hx2
  have hc2 : (7826903661/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7862587451/10000000000) := cos_encl2 _ (685/1024) (isub (7826903661/10000000000) (7862587451/10000000000) (imul_nn (980591169/1250000000) (49029761/62500000) pt72.1 hd2.1 (by norm_num)) (imul_px (-17825691/10000000000) (17825691/10000000000) pt72.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3089507573/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1556034583/2500000000) := sin_encl2 _ (685/1024) (iadd (3089507573/5000000000) (1556034583/2500000000) (imul_nn (6201563929/10000000000) (6201589549/10000000000) pt72.2 hd2.1 (by norm_num)) (imul_px (-22548783/10000000000) (22548783/10000000000) pt72.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5474838593/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (691208061/1250000000) := imul_nn (5474838593/10000000000) (691208061/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (4322157529/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2188681329/5000000000) := imul_nn (4322157529/10000000000) (2188681329/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15474838593/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1941208061/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4322157529/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2188681329/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp64 rp65 h1 h2
  have hx3 : (1106979/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1116125/1048576) := imul_nn (1106979/1048576) (1116125/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2171/2048) (4573/1048576) (by norm_num) hx3
  have hc3 : (4850117173/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4926255669/10000000000) := cos_encl2 _ (2171/2048) (isub (4850117173/10000000000) (4926255669/10000000000) (imul_nn (4888163177/10000000000) (977641933/2000000000) pt73.1 hd3.1 (by norm_num)) (imul_px (-9511501/2500000000) (9511501/2500000000) pt73.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (67987813/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4372579743/5000000000) := sin_encl2 _ (2171/2048) (iadd (67987813/78125000) (4372579743/5000000000) (imul_nn (8723758293/10000000000) (8723841257/10000000000) pt73.2 hd3.1 (by norm_num)) (imul_px (-21318229/10000000000) (21318229/10000000000) pt73.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (110102319/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2819869071/10000000000) := imul_nn (110102319/400000000) (2819869071/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4938843733/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1001174377/2000000000) := imul_nn (4938843733/10000000000) (1001174377/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (2278424571/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18349533559/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4630500631/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9383234543/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp66 rp67 h1 h2
  have hx4 : (1396527/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1408209/1048576) := imul_nn (1396527/1048576) (1408209/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2739/2048) (5841/1048576) (by norm_num) hx4
  have hc4 : (141161151/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (295875241/1250000000) := cos_encl2 _ (2739/2048) (isub (141161151/625000000) (295875241/1250000000) (imul_nn (231277223/1000000000) (1156404057/5000000000) pt74.1 hd4.1 (by norm_num)) (imul_px (-27096907/5000000000) (27096907/5000000000) pt74.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2428959033/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4870876831/5000000000) := sin_encl2 _ (2739/2048) (iadd (2428959033/2500000000) (4870876831/5000000000) (imul_nn (4864359713/5000000000) (304027199/312500000) pt74.2 hd4.1 (by norm_num)) (imul_px (-6441647/5000000000) (6441647/5000000000) pt74.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (552545271/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1170752727/10000000000) := imul_nn (552545271/5000000000) (1170752727/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1188455373/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2409204769/5000000000) := imul_nn (1188455373/2500000000) (2409204769/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1933248711/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9760143143/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7007411377/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14201644081/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp68 rp69 h1 h2
  have hx5 : (25335/16384) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (25545/16384) := imul_nn (25335/16384) (25545/16384) hT hL5 (by norm_num)
  have hd5 := dtrig _ (795/512) (105/16384) (by norm_num) hx5
  have hc5 : (116529527/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (244686159/10000000000) := cos_encl2 _ (795/512) (isub (116529527/10000000000) (244686159/10000000000) (imul_nn (45151497/2500000000) (90304849/5000000000) pt75.1 hd5.1 (by norm_num)) (imul_px (-64076461/10000000000) (64076461/10000000000) pt75.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9997006077/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4999763173/5000000000) := sin_encl2 _ (795/512) (iadd (9997006077/10000000000) (4999763173/5000000000) (imul_nn (9998163549/10000000000) (4999184437/5000000000) pt75.2 hd5.1 (by norm_num)) (imul_px (-36171/312500000) (36171/312500000) pt75.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (12704847/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (108059729/10000000000) := imul_nn (12704847/2500000000) (108059729/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2179884149/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2208024579/5000000000) := imul_nn (2179884149/5000000000) (2208024579/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (9691653249/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3925669203/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4593647763/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18617693239/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp70 rp71 h1 h2
  have hx6 : (1805405/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1820579/1048576) := imul_nn (1805405/1048576) (1820579/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3541/2048) (7587/1048576) (by norm_num) hx6
  have hc6 : (-1646935897/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-300798273/2000000000) := cos_encl2 _ (3541/2048) (isub (-1646935897/10000000000) (-300798273/2000000000) (imul_py (-393871063/2500000000) (-157544301/1000000000) pt76.1 hd6.1 (by norm_num)) (imul_px (-14290329/2000000000) (14290329/2000000000) pt76.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (986345467/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1977302417/2000000000) := sin_encl2 _ (3541/2048) (iadd (986345467/1000000000) (1977302417/2000000000) (imul_nn (9874854129/10000000000) (4937556313/5000000000) pt76.2 hd6.1 (by norm_num)) (imul_nx (-11399459/10000000000) (11399459/10000000000) pt76.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-663012791/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-597050349/10000000000) := imul_px (-663012791/10000000000) (-597050349/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3915567069/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3980048029/10000000000) := imul_nn (3915567069/10000000000) (3980048029/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (18720293707/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (9515647833/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22290158121/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5649435317/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp78 rp79 h1 h2
  have hx7 : (61269/32768) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (61771/32768) := imul_nn (61269/32768) (61771/32768) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3845/2048) (251/32768) (by norm_num) hx7
  have hc7 : (-3091645121/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-736376191/2500000000) := cos_encl2 _ (3845/2048) (isub (-3091645121/10000000000) (-736376191/2500000000) (imul_py (-1509309611/5000000000) (-3018530663/10000000000) pt77.1 hd7.1 (by norm_num)) (imul_px (-73025899/10000000000) (73025899/10000000000) pt77.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1902022903/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4778319459/5000000000) := sin_encl2 _ (3845/2048) (iadd (1902022903/2000000000) (4778319459/5000000000) (imul_nn (9533236873/10000000000) (119168957/125000000) pt77.2 hd7.1 (by norm_num)) (imul_nx (-11561179/5000000000) (11561179/5000000000) pt77.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-35965699/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-8437153/78125000) := imul_px (-35965699/312500000) (-8437153/78125000) hp7 hc7 (by norm_num)
  have hi7 : (3486839133/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3557574667/10000000000) := imul_nn (3486839133/10000000000) (3557574667/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (17569391339/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8975670041/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12888498627/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5231063187/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-8835425197/10000000000) (-8510173929/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (12385041649/5000000000) (25337962313/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-251759893/312500000) (-59060071/78125000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (315133661/400000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (289628103/312500000) := iadd (315133661/400000000) (289628103/312500000) (iadd (15934658101/10000000000) (525868387/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16883086989/10000000000) (3478072141/2000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-6436659781/5000000000) (-3121433261/2500000000) hM hI7 (by norm_num)
  have f3 := icmul (24407873931/10000000000) (24903022669/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (1116449341/2500000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (45748487/78125000) := isub (1116449341/2500000000) (45748487/78125000) (isub (29368820033/10000000000) (30263680267/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (315133661/400000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1116449341/2500000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (65/128) (33/64) (31/32) (3122761/8388608) (315133661/400000000) (1116449341/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx8 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (61/64) ≤ t) (h4 : t ≤ (123/128)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (61/64) ≤ t ∧ t ≤ (123/128) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2 : (692747/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (698869/1048576) := imul_nn (692747/1048576) (698869/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1359/2048) (3061/1048576) (by norm_num) hx2
  have hc2 : (3929971897/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3947969083/5000000000) := cos_encl2 _ (1359/2048) (isub (3929971897/5000000000) (3947969083/5000000000) (imul_nn (1969481049/2500000000) (1969489441/2500000000) pt44.1 hd2.1 (by norm_num)) (imul_px (-8990201/5000000000) (8990201/5000000000) pt44.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (613634179/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (309118133/500000000) := sin_encl2 _ (1359/2048) (iadd (613634179/1000000000) (309118133/500000000) (imul_nn (3079669551/5000000000) (1539841337/2500000000) pt44.2 hd2.1 (by norm_num)) (imul_px (-359333/156250000) (359333/156250000) pt44.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5438725769/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5523129873/10000000000) := imul_nn (5438725769/10000000000) (5523129873/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (66344861/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1081125231/2500000000) := imul_nn (66344861/156250000) (1081125231/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (15438725769/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15523129873/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (66344861/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1081125231/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp36 rp37 h1 h2
  have hx3 : (274423/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (276745/262144) := imul_nn (274423/262144) (276745/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2153/2048) (1161/262144) (by norm_num) hx3
  have hc3 : (985240127/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5003139201/10000000000) := cos_encl2 _ (2153/2048) (isub (985240127/2000000000) (5003139201/10000000000) (imul_nn (1241161393/2500000000) (620586783/1250000000) pt47.1 hd3.1 (by norm_num)) (imul_px (-38444937/10000000000) (38444937/10000000000) pt47.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2164617249/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8702530039/10000000000) := sin_encl2 _ (2153/2048) (iadd (2164617249/2500000000) (8702530039/10000000000) (imul_nn (173609139/200000000) (1736108417/2000000000) pt47.2 hd3.1 (by norm_num)) (imul_px (-10993977/5000000000) (10993977/5000000000) pt47.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (137407781/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2839403143/10000000000) := imul_nn (137407781/500000000) (2839403143/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4830258043/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (493889739/1000000000) := imul_nn (4830258043/10000000000) (493889739/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (18186881389/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2295316627/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9076329147/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4631699157/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4 : (1385355/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1396853/1048576) := imul_nn (1385355/1048576) (1396853/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2717/2048) (5749/1048576) (by norm_num) hx4
  have hc4 : (2363944749/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (77199467/312500000) := cos_encl2 _ (2717/2048) (isub (2363944749/10000000000) (77199467/312500000) (imul_nn (2417145681/10000000000) (604295503/2500000000) pt50.1 hd4.1 (by norm_num)) (imul_px (-13300233/2500000000) (13300233/2500000000) pt50.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9690066439/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2429179381/2500000000) := sin_encl2 _ (2717/2048) (iadd (9690066439/10000000000) (2429179381/2500000000) (imul_nn (485165953/500000000) (9703464903/10000000000) pt50.2 hd4.1 (by norm_num)) (imul_px (-13252621/10000000000) (13252621/10000000000) pt50.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (226372053/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (241744849/2000000000) := imul_nn (226372053/2000000000) (241744849/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2319809119/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2377127821/5000000000) := imul_nn (2319809119/5000000000) (2377127821/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (9659370827/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19571257261/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2743189477/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3504413489/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5 : (25125/16384) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (25339/16384) := imul_nn (25125/16384) (25339/16384) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1577/1024) (107/16384) (by norm_num) hx5
  have hc5 : (121120431/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4660011/125000000) := cos_encl2 _ (1577/1024) (isub (121120431/5000000000) (4660011/125000000) (imul_nn (307517591/10000000000) (307524151/10000000000) pt53.1 hd5.1 (by norm_num)) (imul_px (-65276729/10000000000) (65276729/10000000000) pt53.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1998609761/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4998639347/5000000000) := sin_encl2 _ (1577/1024) (iadd (1998609761/2000000000) (4998639347/5000000000) (imul_nn (2498764293/2500000000) (9995270327/10000000000) pt53.2 hd5.1 (by norm_num)) (imul_px (-2008367/10000000000) (2008367/10000000000) pt53.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (51509747/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (162581333/10000000000) := imul_nn (51509747/5000000000) (162581333/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2124907477/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4359890169/10000000000) := imul_nn (2124907477/5000000000) (4359890169/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4855440287/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9866919297/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17965762339/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (147020353/80000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp42 rp43 h1 h2
  have hx6 : (1790727/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1805561/1048576) := imul_nn (1790727/1048576) (1805561/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (439/256) (7417/1048576) (by norm_num) hx6
  have hc6 : (-1505499279/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-170682561/1250000000) := cos_encl2 _ (439/256) (isub (-1505499279/10000000000) (-170682561/1250000000) (imul_py (-17943723/125000000) (-1435461927/10000000000) pt56.1 hd6.1 (by norm_num)) (imul_px (-70001439/10000000000) (70001439/10000000000) pt56.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9886029541/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (396263393/400000000) := sin_encl2 _ (439/256) (iadd (9886029541/10000000000) (396263393/400000000) (imul_nn (1979236679/2000000000) (9896430971/10000000000) pt56.2 hd6.1 (by norm_num)) (imul_nx (-5076927/5000000000) (5076927/5000000000) pt56.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-597649407/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-105418329/2000000000) := imul_px (-597649407/10000000000) (-105418329/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (3816180421/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (15362077/39062500) := imul_nn (3816180421/10000000000) (15362077/39062500) hp6 hs6 (by norm_num)
  have hS6 : (18824111741/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (19206746949/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (544548569/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22310235837/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp80 rp81 h1 h2
  have hx7 : (1944789/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1960747/1048576) := imul_nn (1944789/1048576) (1960747/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1907/1024) (7979/1048576) (by norm_num) hx7
  have hc7 : (-2946856161/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1400503083/5000000000) := cos_encl2 _ (1907/1024) (isub (-2946856161/10000000000) (-1400503083/5000000000) (imul_py (-2873972767/10000000000) (-71847239/250000000) pt59.1 hd7.1 (by norm_num)) (imul_px (-36441697/5000000000) (36441697/5000000000) pt59.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9555968251/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9599983781/10000000000) := sin_encl2 _ (1907/1024) (iadd (9555968251/10000000000) (9599983781/10000000000) (imul_nn (4788918683/5000000000) (4789057333/5000000000) pt59.2 hd7.1 (by norm_num)) (imul_nx (-4373823/2000000000) (4373823/2000000000) pt59.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-540225973/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-249055151/2500000000) := imul_px (-540225973/5000000000) (-249055151/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1699362997/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1759896071/5000000000) := imul_nn (1699362997/5000000000) (1759896071/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (3548731959/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3642105269/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12590334377/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25830027979/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-8820723699/10000000000) (-519833783/625000000) hM hS7 (by norm_num)
  have e2 := imul_nn (12000162453/5000000000) (1551315157/625000000) hT hI7 (by norm_num)
  have e3 := icmul (-3781581811/5000000000) (-1743386057/2500000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (1523287517/2000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (2382539439/2500000000) := iadd (1523287517/2000000000) (2382539439/2500000000) (iadd (15179601207/10000000000) (515740687/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8455962871/5000000000) (874958883/500000000) hT hS7 (by norm_num)
  have f2 := imul_py (-12511419803/10000000000) (-5901719239/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (11895540979/5000000000) (12319272497/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (2038409613/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (1243903101/2000000000) := isub (2038409613/5000000000) (1243903101/2000000000) (isub (1435768211/500000000) (30010597463/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1523287517/2000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2038409613/5000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (33/64) (17/32) (123/128) (6151293/16777216) (1523287517/2000000000) (2038409613/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx9 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (123/128) ≤ t) (h4 : t ≤ (31/32)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (123/128) ≤ t ∧ t ≤ (31/32) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2 : (349213/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (352227/524288) := imul_nn (349213/524288) (352227/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (685/1024) (1507/524288) (by norm_num) hx2
  have hc2 : (7826903661/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7862587451/10000000000) := cos_encl2 _ (685/1024) (isub (7826903661/10000000000) (7862587451/10000000000) (imul_nn (980591169/1250000000) (49029761/62500000) pt72.1 hd2.1 (by norm_num)) (imul_px (-17825691/10000000000) (17825691/10000000000) pt72.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3089507573/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1556034583/2500000000) := sin_encl2 _ (685/1024) (iadd (3089507573/5000000000) (1556034583/2500000000) (imul_nn (6201563929/10000000000) (6201589549/10000000000) pt72.2 hd2.1 (by norm_num)) (imul_px (-22548783/10000000000) (22548783/10000000000) pt72.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5415863491/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5499801381/10000000000) := imul_nn (5415863491/10000000000) (5499801381/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4275599137/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4353722589/10000000000) := imul_nn (4275599137/10000000000) (4353722589/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15415863491/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15499801381/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4275599137/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4353722589/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp36 rp37 h1 h2
  have hx3 : (1106979/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1116125/1048576) := imul_nn (1106979/1048576) (1116125/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2171/2048) (4573/1048576) (by norm_num) hx3
  have hc3 : (4850117173/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4926255669/10000000000) := cos_encl2 _ (2171/2048) (isub (4850117173/10000000000) (4926255669/10000000000) (imul_nn (4888163177/10000000000) (977641933/2000000000) pt73.1 hd3.1 (by norm_num)) (imul_px (-9511501/2500000000) (9511501/2500000000) pt73.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (67987813/78125000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4372579743/5000000000) := sin_encl2 _ (2171/2048) (iadd (67987813/78125000) (4372579743/5000000000) (imul_nn (8723758293/10000000000) (8723841257/10000000000) pt73.2 hd3.1 (by norm_num)) (imul_px (-21318229/10000000000) (21318229/10000000000) pt73.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2705711309/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2795769869/10000000000) := imul_nn (2705711309/10000000000) (2795769869/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4854787969/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2481545319/5000000000) := imul_nn (4854787969/10000000000) (2481545319/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (45303937/25000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (14636457/8000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4565193553/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9316813227/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4 : (1396527/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1408209/1048576) := imul_nn (1396527/1048576) (1408209/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2739/2048) (5841/1048576) (by norm_num) hx4
  have hc4 : (141161151/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (295875241/1250000000) := cos_encl2 _ (2739/2048) (isub (141161151/625000000) (295875241/1250000000) (imul_nn (231277223/1000000000) (1156404057/5000000000) pt74.1 hd4.1 (by norm_num)) (imul_px (-27096907/5000000000) (27096907/5000000000) pt74.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2428959033/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4870876831/5000000000) := sin_encl2 _ (2739/2048) (iadd (2428959033/2500000000) (4870876831/5000000000) (imul_nn (4864359713/5000000000) (304027199/312500000) pt74.2 hd4.1 (by norm_num)) (imul_px (-6441647/5000000000) (6441647/5000000000) pt74.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (270352677/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (579070671/5000000000) := imul_nn (270352677/2500000000) (579070671/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (930391361/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2383252739/5000000000) := imul_nn (930391361/2000000000) (2383252739/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (4800746377/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1215857037/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13782343911/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2816663741/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5 : (25335/16384) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (25545/16384) := imul_nn (25335/16384) (25545/16384) hT hL5 (by norm_num)
  have hd5 := dtrig _ (795/512) (105/16384) (by norm_num) hx5
  have hc5 : (116529527/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (244686159/10000000000) := cos_encl2 _ (795/512) (isub (116529527/10000000000) (244686159/10000000000) (imul_nn (45151497/2500000000) (90304849/5000000000) pt75.1 hd5.1 (by norm_num)) (imul_px (-64076461/10000000000) (64076461/10000000000) pt75.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9997006077/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4999763173/5000000000) := sin_encl2 _ (795/512) (iadd (9997006077/10000000000) (4999763173/5000000000) (imul_nn (9998163549/10000000000) (4999184437/5000000000) pt75.2 hd5.1 (by norm_num)) (imul_px (-36171/312500000) (36171/312500000) pt75.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (2477867/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (106709517/10000000000) := imul_nn (2477867/500000000) (106709517/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1062874473/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4360870387/10000000000) := imul_nn (1062874473/2500000000) (4360870387/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (150410491/78125000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19560422109/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18033841803/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4611047273/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp42 rp43 h1 h2
  have hx6 : (1805405/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1820579/1048576) := imul_nn (1805405/1048576) (1820579/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3541/2048) (7587/1048576) (by norm_num) hx6
  have hc6 : (-1646935897/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-300798273/2000000000) := cos_encl2 _ (3541/2048) (isub (-1646935897/10000000000) (-300798273/2000000000) (imul_py (-393871063/2500000000) (-157544301/1000000000) pt76.1 hd6.1 (by norm_num)) (imul_px (-14290329/2000000000) (14290329/2000000000) pt76.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (986345467/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1977302417/2000000000) := sin_encl2 _ (3541/2048) (iadd (986345467/1000000000) (1977302417/2000000000) (imul_nn (9874854129/10000000000) (4937556313/5000000000) pt76.2 hd6.1 (by norm_num)) (imul_nx (-11399459/10000000000) (11399459/10000000000) pt76.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-81724571/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-145141747/2500000000) := imul_px (-81724571/1250000000) (-145141747/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (1903733063/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (784944657/2000000000) := imul_nn (1903733063/5000000000) (784944657/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (464968657/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (18979855121/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21841307929/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22368912377/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp80 rp81 h1 h2
  have hx7 : (61269/32768) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (61771/32768) := imul_nn (61269/32768) (61771/32768) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3845/2048) (251/32768) (by norm_num) hx7
  have hc7 : (-3091645121/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-736376191/2500000000) := cos_encl2 _ (3845/2048) (isub (-3091645121/10000000000) (-736376191/2500000000) (imul_py (-1509309611/5000000000) (-3018530663/10000000000) pt77.1 hd7.1 (by norm_num)) (imul_px (-73025899/10000000000) (73025899/10000000000) pt77.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1902022903/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4778319459/5000000000) := sin_encl2 _ (3845/2048) (iadd (1902022903/2000000000) (4778319459/5000000000) (imul_nn (9533236873/10000000000) (119168957/125000000) pt77.2 hd7.1 (by norm_num)) (imul_nx (-11561179/5000000000) (11561179/5000000000) pt77.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1133538187/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-130951717/1250000000) := imul_px (-1133538187/10000000000) (-130951717/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (3382417413/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3503899937/10000000000) := imul_nn (3382417413/10000000000) (3503899937/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (17465208093/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3586448277/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12611862671/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12936406157/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-8685929421/10000000000) (-8186816293/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (2423842357/1000000000) (2506428693/1000000000) hT hI7 (by norm_num)
  have e3 := icmul (-7934767309/10000000000) (-916662019/1250000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (190443171/250000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (1908834897/2000000000) := iadd (190443171/250000000) (1908834897/2000000000) (iadd (15552494149/10000000000) (16877470637/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16782973401/10000000000) (8685929421/5000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-2506428693/2000000000) (-5911810627/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (23676921891/10000000000) (24527299559/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (509911887/1250000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (194596263/312500000) := isub (509911887/1250000000) (194596263/312500000) (isub (5721318931/2000000000) (29904002307/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (190443171/250000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (509911887/1250000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (33/64) (17/32) (31/32) (6151293/16777216) (190443171/250000000) (509911887/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (15/16) ≤ t) (h4 : t ≤ (31/32)) : ZC σ t := by
  rcases le_total t (61/64) with g1 | g1
  · 
    rcases le_total σ (33/64) with g2 | g2
    · 
      rcases le_total t (121/128) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      rcases le_total t (121/128) with g4 | g4
      · 
        exact bx2 σ t g2 h2 h3 g4
      · 
        exact bx3 σ t g2 h2 g4 g1
  · 
    rcases le_total σ (33/64) with g5 | g5
    · 
      rcases le_total t (123/128) with g6 | g6
      · 
        rcases le_total σ (65/128) with g7 | g7
        · 
          exact bx4 σ t h1 g7 g1 g6
        · 
          exact bx5 σ t g7 g5 g1 g6
      · 
        rcases le_total σ (65/128) with g8 | g8
        · 
          exact bx6 σ t h1 g8 g6 h4
        · 
          exact bx7 σ t g8 g5 g6 h4
    · 
      rcases le_total t (123/128) with g9 | g9
      · 
        exact bx8 σ t g5 h2 g1 g9
      · 
        exact bx9 σ t g5 h2 g9 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (17/32) → (15/16) ≤ |s.im| → |s.im| ≤ (31/32) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T100_c20
end EM

#print axioms EM.RB_T100_c20.zeta_ne_zero_rect
