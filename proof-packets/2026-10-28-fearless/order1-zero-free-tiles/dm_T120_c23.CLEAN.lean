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

namespace RB_T120_c23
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

theorem pt0 : ((8078088247/10000000000) ≤ Real.cos (1291/2048) ∧ Real.cos (1291/2048) ≤ (1009761031/1250000000)) ∧ ((5894445713/10000000000) ≤ Real.sin (1291/2048) ∧ Real.sin (1291/2048) ≤ (2947222857/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((5411237971/10000000000) ≤ Real.cos (1023/1024) ∧ Real.cos (1023/1024) ≤ (1352809493/2500000000)) ∧ ((4204714723/5000000000) ≤ Real.sin (1023/1024) ∧ Real.sin (1023/1024) ≤ (8409429447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1525550973/5000000000) ≤ Real.cos (1291/1024) ∧ Real.cos (1291/1024) ≤ (3051101947/10000000000)) ∧ ((297599079/312500000) ≤ Real.sin (1291/1024) ∧ Real.sin (1291/1024) ≤ (9523170529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 19 32 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 18 32 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((1072109669/10000000000) ≤ Real.cos (2997/2048) ∧ Real.cos (2997/2048) ≤ (107210967/1000000000)) ∧ ((9942362941/10000000000) ≤ Real.sin (2997/2048) ∧ Real.sin (2997/2048) ≤ (4971181471/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 19 32 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 18 32 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1999919629/2500000000) ≤ Real.cos (659/1024) ∧ Real.cos (659/1024) ≤ (7999678517/10000000000)) ∧ ((6000428621/10000000000) ≤ Real.sin (659/1024) ∧ Real.sin (659/1024) ≤ (3000214311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt13 : ((5237653193/10000000000) ≤ Real.cos (261/256) ∧ Real.cos (261/256) ≤ (2618826597/5000000000)) ∧ ((1703725201/2000000000) ≤ Real.sin (261/256) ∧ Real.sin (261/256) ≤ (4259313003/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt14 : ((560731717/2000000000) ≤ Real.cos (2635/2048) ∧ Real.cos (2635/2048) ≤ (1401829293/5000000000)) ∧ ((2399733039/2500000000) ≤ Real.sin (2635/2048) ∧ Real.sin (2635/2048) ≤ (9598932157/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt15 : ((770674893/10000000000) ≤ Real.cos (3059/2048) ∧ Real.cos (3059/2048) ≤ (385337447/5000000000)) ∧ ((9970258783/10000000000) ≤ Real.sin (3059/2048) ∧ Real.sin (3059/2048) ≤ (311570587/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt16 : ((8040509839/10000000000) ≤ Real.cos (163/256) ∧ Real.cos (163/256) ≤ (100506373/125000000)) ∧ ((743200443/1250000000) ≤ Real.sin (163/256) ∧ Real.sin (163/256) ≤ (1189120709/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp17 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp18 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt19 : ((5324725507/10000000000) ≤ Real.cos (2067/2048) ∧ Real.cos (2067/2048) ≤ (1331181377/2500000000)) ∧ ((846447271/1000000000) ≤ Real.sin (2067/2048) ∧ Real.sin (2067/2048) ≤ (8464472711/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp20 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt22 : ((2929959697/10000000000) ≤ Real.cos (163/128) ∧ Real.cos (163/128) ≤ (1464979849/5000000000)) ∧ ((9561136761/10000000000) ≤ Real.sin (163/128) ∧ Real.sin (163/128) ≤ (4780568381/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp23 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt25 : ((1980714649/2500000000) ≤ Real.cos (21/32) ∧ Real.cos (21/32) ≤ (7922858597/10000000000)) ∧ ((610150077/1000000000) ≤ Real.sin (21/32) ∧ Real.sin (21/32) ≤ (6101500771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((5061865691/10000000000) ≤ Real.cos (1065/1024) ∧ Real.cos (1065/1024) ≤ (1265466423/2500000000)) ∧ ((1078030001/1250000000) ≤ Real.sin (1065/1024) ∧ Real.sin (1065/1024) ≤ (8624240009/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((638584417/2500000000) ≤ Real.cos (21/16) ∧ Real.cos (21/16) ≤ (2554337669/10000000000)) ∧ ((4834132783/5000000000) ≤ Real.sin (21/16) ∧ Real.sin (21/16) ≤ (9668265567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((468533861/10000000000) ≤ Real.cos (3121/2048) ∧ Real.cos (3121/2048) ≤ (234266931/5000000000)) ∧ ((998901777/1000000000) ≤ Real.sin (3121/2048) ∧ Real.sin (3121/2048) ≤ (9989017771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((245054147/312500000) ≤ Real.cos (1371/2048) ∧ Real.cos (1371/2048) ≤ (1568346541/2000000000)) ∧ ((6205419259/10000000000) ≤ Real.sin (1371/2048) ∧ Real.sin (1371/2048) ≤ (310270963/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((2439843979/5000000000) ≤ Real.cos (2173/2048) ∧ Real.cos (2173/2048) ≤ (4879687959/10000000000)) ∧ ((4364305369/5000000000) ≤ Real.sin (2173/2048) ∧ Real.sin (2173/2048) ≤ (8728610739/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((1149277181/5000000000) ≤ Real.cos (1371/1024) ∧ Real.cos (1371/1024) ≤ (2298554363/10000000000)) ∧ ((973224783/1000000000) ≤ Real.sin (1371/1024) ∧ Real.sin (1371/1024) ≤ (9732247831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((8298173/500000000) ≤ Real.cos (3183/2048) ∧ Real.cos (3183/2048) ≤ (165963461/10000000000)) ∧ ((9998622711/10000000000) ≤ Real.sin (3183/2048) ∧ Real.sin (3183/2048) ≤ (1249827839/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((-396281791/2500000000) ≤ Real.cos (3543/2048) ∧ Real.cos (3543/2048) ≤ (-1585127163/10000000000)) ∧ ((4936784679/5000000000) ≤ Real.sin (3543/2048) ∧ Real.sin (3543/2048) ≤ (9873569359/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 19 32 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 18 32 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((7883969011/10000000000) ≤ Real.cos (1357/2048) ∧ Real.cos (1357/2048) ≤ (1970992253/2500000000)) ∧ ((6151669093/10000000000) ≤ Real.sin (1357/2048) ∧ Real.sin (1357/2048) ≤ (3075834547/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((4968932217/10000000000) ≤ Real.cos (269/256) ∧ Real.cos (269/256) ≤ (2484466109/5000000000)) ∧ ((4339058441/5000000000) ≤ Real.sin (269/256) ∧ Real.sin (269/256) ≤ (8678116883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((2426656897/10000000000) ≤ Real.cos (2715/2048) ∧ Real.cos (2715/2048) ≤ (1213328449/5000000000)) ∧ ((4850549873/5000000000) ≤ Real.sin (2715/2048) ∧ Real.sin (2715/2048) ≤ (9701099747/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((19830313/625000000) ≤ Real.cos (197/128) ∧ Real.cos (197/128) ≤ (317285009/10000000000)) ∧ ((9994965243/10000000000) ≤ Real.sin (197/128) ∧ Real.sin (197/128) ≤ (2498741311/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (9/10) ≤ t) (h4 : t ≤ (147/160)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/10) ≤ t ∧ t ≤ (147/160) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (654135/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (667849/1048576) := imul_nn (654135/1048576) (667849/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1291/2048) (6857/1048576) (by norm_num) hx2
  have hc2 : (502460607/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8116634061/10000000000) := cos_encl2 _ (1291/2048) (isub (502460607/625000000) (8116634061/10000000000) (imul_nn (323116621/400000000) (1009761031/1250000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-38545813/10000000000) (38545813/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (233659771/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5947271119/10000000000) := sin_encl2 _ (1291/2048) (iadd (233659771/400000000) (5947271119/10000000000) (imul_nn (18419749/31250000) (2947222857/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-10565081/2000000000) (10565081/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (332939523/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5495999359/10000000000) := imul_nn (332939523/625000000) (5495999359/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3870680189/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4027063191/10000000000) := imul_nn (3870680189/10000000000) (4027063191/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (957939523/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15495999359/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3870680189/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4027063191/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1036723/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1058381/1048576) := imul_nn (1036723/1048576) (1058381/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1023/1024) (10829/1048576) (by norm_num) hx3
  have hc3 : (42592819/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5498085003/10000000000) := cos_encl2 _ (1023/1024) (isub (42592819/80000000) (5498085003/10000000000) (imul_nn (2705474703/5000000000) (1352809493/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-86847031/10000000000) (86847031/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4176548653/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8465313137/10000000000) := sin_encl2 _ (1023/1024) (iadd (4176548653/5000000000) (8465313137/10000000000) (imul_nn (2102245249/2500000000) (8409429447/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-5588369/1000000000) (5588369/1000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (554607241/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1481838543/5000000000) := imul_nn (554607241/2000000000) (1481838543/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (870135081/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4563125989/10000000000) := imul_nn (870135081/2000000000) (4563125989/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (18100068573/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3691935289/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4110677797/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (429509459/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1308271/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1335697/1048576) := imul_nn (1308271/1048576) (1335697/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1291/1024) (13713/1048576) (by norm_num) hx4
  have hc4 : (117051981/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3175643457/10000000000) := cos_encl2 _ (1291/1024) (isub (117051981/400000000) (3175643457/10000000000) (imul_nn (610168207/2000000000) (3051101947/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-12454151/1000000000) (12454151/1000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9482454661/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1912614407/2000000000) := sin_encl2 _ (1291/1024) (iadd (9482454661/10000000000) (1912614407/2000000000) (imul_nn (9522356167/10000000000) (9523170529/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19950753/5000000000) (19950753/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (40150923/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (364009857/2500000000) := imul_nn (40150923/312500000) (364009857/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4163393979/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4384689313/10000000000) := imul_nn (4163393979/10000000000) (4384689313/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (19384898109/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19915715873/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (12384749573/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12974878493/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (379607/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (387625/262144) := imul_nn (379607/262144) (387625/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2997/2048) (4009/262144) (by norm_num) hx5
  have hc5 : (919934533/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1224159433/10000000000) := cos_encl2 _ (2997/2048) (isub (919934533/10000000000) (1224159433/10000000000) (imul_nn (133998037/1250000000) (107210967/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-152049763/10000000000) (152049763/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9924804379/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4979379423/5000000000) := sin_encl2 _ (2997/2048) (iadd (9924804379/10000000000) (4979379423/5000000000) (imul_nn (9941200283/10000000000) (4971181471/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-128093/78125000) (128093/78125000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (353788163/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (99014201/2000000000) := imul_nn (353788163/10000000000) (99014201/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (381687847/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1006873087/2500000000) := imul_nn (381687847/1000000000) (1006873087/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (308416973/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10205393439/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (16201628043/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17002370841/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-446485963/500000000) (-4009420649/5000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (7290732619/5000000000) (15620928211/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (353788163/2000000000) (99014201/400000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (7420686793/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (5038720969/5000000000) := iadd (7420686793/10000000000) (5038720969/5000000000) (iadd (2825872989/5000000000) (7602086913/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4441204411/2500000000) (3750482089/2000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-7438537243/10000000000) (-205684731/312500000) hM hI5 (by norm_num)
  have f3 := icmul (381687847/200000000) (1006873087/500000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (131539603/312500000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (3553277669/5000000000) := isub (131539603/312500000) (3553277669/5000000000) (isub (6086682259/2500000000) (3273868461/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7420686793/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (131539603/312500000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (9/16) (19/32) (147/160) (6784993/16777216) (7420686793/10000000000) (131539603/312500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (147/160) ≤ t) (h4 : t ≤ (15/16)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/160) ≤ t ∧ t ≤ (15/16) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (667763/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (681869/1048576) := imul_nn (667763/1048576) (681869/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (659/1024) (7053/1048576) (by norm_num) hx2
  have hc2 : (7959137079/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (804003899/1000000000) := cos_encl2 _ (659/1024) (isub (7959137079/10000000000) (804003899/1000000000) (imul_nn (499968597/625000000) (7999678517/10000000000) pt12.1 hd2.1 (by norm_num)) (imul_px (-40360473/10000000000) (40360473/10000000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (237859397/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (302711829/500000000) := sin_encl2 _ (659/1024) (iadd (237859397/400000000) (302711829/500000000) (imul_nn (6000292883/10000000000) (3000214311/5000000000) pt12.2 hd2.1 (by norm_num)) (imul_px (-26903979/5000000000) (26903979/5000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (164808399/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (54441347/100000000) := imul_nn (164808399/312500000) (54441347/100000000) hp2 hc2 (by norm_num)
  have hi2 : (39402489/100000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (512436561/1250000000) := imul_nn (39402489/100000000) (512436561/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (477308399/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (154441347/100000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (39402489/100000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (512436561/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (264533/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (269995/262144) := imul_nn (264533/262144) (269995/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (261/256) (2731/262144) (by norm_num) hx3
  have hc3 : (2574311221/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2663199857/5000000000) := cos_encl2 _ (261/256) (isub (2574311221/5000000000) (2663199857/5000000000) (imul_nn (2618684481/5000000000) (2618826597/5000000000) pt13.1 hd3.1 (by norm_num)) (imul_px (-2218663/250000000) (2218663/250000000) pt13.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8463598179/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4286595777/5000000000) := sin_encl2 _ (261/256) (iadd (8463598179/10000000000) (4286595777/5000000000) (imul_nn (8518163727/10000000000) (4259313003/5000000000) pt13.2 hd3.1 (by norm_num)) (imul_px (-13641387/2500000000) (13641387/2500000000) pt13.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (167602389/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (143556609/500000000) := imul_nn (167602389/625000000) (143556609/500000000) hp3 hc3 (by norm_num)
  have hi3 : (4408229317/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2310638281/5000000000) := imul_nn (4408229317/10000000000) (2310638281/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1122219187/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (57235209/31250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8348478217/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (174415381/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1335457/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1362783/1048576) := imul_nn (1335457/1048576) (1362783/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2635/2048) (13663/1048576) (by norm_num) hx4
  have hc4 : (334793249/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2928733173/10000000000) := cos_encl2 _ (2635/2048) (isub (334793249/1250000000) (2928733173/10000000000) (imul_nn (2803420579/10000000000) (1401829293/5000000000) pt14.1 hd4.1 (by norm_num)) (imul_px (-125074587/10000000000) (125074587/10000000000) pt14.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9561585473/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (385418559/400000000) := sin_encl2 _ (2635/2048) (iadd (9561585473/10000000000) (385418559/400000000) (imul_nn (9598117291/10000000000) (9598932157/10000000000) pt14.2 hd4.1 (by norm_num)) (imul_px (-18265909/5000000000) (18265909/5000000000) pt14.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (58798117/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (671415263/5000000000) := imul_nn (58798117/500000000) (671415263/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4198137383/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (176715247/400000000) := imul_nn (4198137383/10000000000) (176715247/400000000) hp4 hs4 (by norm_num)
  have hS4 : (4782867333/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9829048703/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (31366539/25000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (525546009/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (775137/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (791071/524288) := imul_nn (775137/524288) (791071/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3059/2048) (7967/524288) (by norm_num) hx5
  have hc5 : (61907939/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (922181417/10000000000) := cos_encl2 _ (3059/2048) (isub (61907939/1000000000) (922181417/10000000000) (imul_nn (770585913/10000000000) (385337447/5000000000) pt15.1 hd5.1 (by norm_num)) (imul_px (-151506523/10000000000) (151506523/10000000000) pt15.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (995739659/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4990984921/5000000000) := sin_encl2 _ (3059/2048) (iadd (995739659/1000000000) (4990984921/5000000000) (imul_nn (155767307/156250000) (311570587/312500000) pt15.2 hd5.1 (by norm_num)) (imul_px (-5855529/5000000000) (5855529/5000000000) pt15.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (238085377/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (372945933/10000000000) := imul_nn (238085377/10000000000) (372945933/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3829412773/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (504609909/1250000000) := imul_nn (3829412773/10000000000) (504609909/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (19369554709/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (20031043339/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (16376028373/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17175529497/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-8763581461/10000000000) (-4918051/6250000) hM hS5 (by norm_num)
  have e2 := imul_nn (15045476067/10000000000) (2012757363/1250000000) hT hI5 (by norm_num)
  have e3 := icmul (238085377/2000000000) (372945933/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (7472321491/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (10097906969/10000000000) := iadd (7472321491/10000000000) (10097906969/10000000000) (iadd (3140947303/5000000000) (1029147163/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4448944597/2500000000) (18779103131/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-1502858831/2000000000) (-3326380763/5000000000) hM hI5 (by norm_num)
  have f3 := icmul (3829412773/2000000000) (504609909/250000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (2132071777/5000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (7146333421/10000000000) := isub (2132071777/5000000000) (7146333421/10000000000) (isub (12224269957/5000000000) (13146698643/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7472321491/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2132071777/5000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (9/16) (19/32) (15/16) (6784993/16777216) (7472321491/10000000000) (2132071777/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (9/10) ≤ t) (h4 : t ≤ (15/16)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/10) ≤ t ∧ t ≤ (15/16) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp17 rp18 h1 h2
  have hx2 : (40869/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (42587/65536) := imul_nn (40869/65536) (42587/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (163/256) (859/65536) (by norm_num) hx2
  have hc2 : (995236043/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8118440649/10000000000) := cos_encl2 _ (163/256) (isub (995236043/1250000000) (8118440649/10000000000) (imul_nn (8039819153/10000000000) (100506373/125000000) pt16.1 hd2.1 (by norm_num)) (imul_px (-77930809/10000000000) (77930809/10000000000) pt16.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2919851719/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6050992919/10000000000) := sin_encl2 _ (163/256) (iadd (2919851719/5000000000) (6050992919/10000000000) (imul_nn (1486273203/2500000000) (1189120709/2000000000) pt16.2 hd2.1 (by norm_num)) (imul_px (-52694687/5000000000) (52694687/5000000000) pt16.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5162644603/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5379428627/10000000000) := imul_nn (5162644603/10000000000) (5379428627/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (946644569/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4009499599/10000000000) := imul_nn (946644569/2500000000) (4009499599/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15162644603/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15379428627/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (946644569/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4009499599/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp20 rp21 h1 h2
  have hx3 : (259157/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (269995/262144) := imul_nn (259157/262144) (269995/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2067/2048) (5419/262144) (by norm_num) hx3
  have hc3 : (1287152887/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1374925443/2500000000) := cos_encl2 _ (2067/2048) (isub (1287152887/2500000000) (1374925443/2500000000) (imul_nn (1330896953/2500000000) (1331181377/2500000000) pt19.1 hd3.1 (by norm_num)) (imul_px (-21872033/1250000000) (21872033/1250000000) pt19.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (835259227/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8574544609/10000000000) := sin_encl2 _ (2067/2048) (iadd (835259227/1000000000) (8574544609/10000000000) (imul_nn (1057833021/1250000000) (8464472711/10000000000) pt19.2 hd3.1 (by norm_num)) (imul_px (-55035949/5000000000) (55035949/5000000000) pt19.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2591129919/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (22378891/78125000) := imul_nn (2591129919/10000000000) (22378891/78125000) hp3 hc3 (by norm_num)
  have hi3 : (2101794973/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1116504463/2500000000) := imul_nn (2101794973/5000000000) (1116504463/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (8876887261/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (729757067/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3995084111/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8475517451/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp23 rp24 h1 h2
  have hx4 : (1307809/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1362783/1048576) := imul_nn (1307809/1048576) (1362783/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (163/128) (27487/1048576) (by norm_num) hx4
  have hc4 : (1339160387/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (198786997/625000000) := cos_encl2 _ (163/128) (isub (1339160387/5000000000) (198786997/625000000) (imul_nn (732238257/2500000000) (1464979849/5000000000) pt22.1 hd4.1 (by norm_num)) (imul_px (-125316127/5000000000) (125316127/5000000000) pt22.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9481046841/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9637941689/10000000000) := sin_encl2 _ (163/128) (iadd (9481046841/10000000000) (9637941689/10000000000) (imul_nn (1194731471/1250000000) (4780568381/5000000000) pt22.2 hd4.1 (by norm_num)) (imul_px (-76804927/10000000000) (76804927/10000000000) pt22.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (563047393/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (698240427/5000000000) := imul_nn (563047393/5000000000) (698240427/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (996571949/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4231665437/10000000000) := imul_nn (996571949/2500000000) (4231665437/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4719967327/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19640407529/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5988228009/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1588397861/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-7978915559/10000000000) (-707995099/1000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (673675651/625000000) (5956491979/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (563047393/1250000000) (698240427/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (7304274001/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (325592387/312500000) := iadd (7304274001/10000000000) (325592387/312500000) (iadd (2799894857/10000000000) (604129121/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16991882377/10000000000) (18412882059/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-5162293049/10000000000) (-2245585503/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (996571949/625000000) (4231665437/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (911278327/2000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (1907505981/2500000000) := isub (911278327/2000000000) (1907505981/2500000000) (isub (21483053383/10000000000) (5893793777/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7304274001/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (911278327/2000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (19/32) (5/8) (15/16) (3683129/8388608) (7304274001/10000000000) (911278327/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (15/16) ≤ t) (h4 : t ≤ (153/160)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (15/16) ≤ t ∧ t ≤ (153/160) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (170309/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (173755/262144) := imul_nn (170309/262144) (173755/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (21/32) (1723/262144) (by norm_num) hx2
  have hc2 : (3941291991/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3981481037/5000000000) := cos_encl2 _ (21/32) (isub (3941291991/5000000000) (3981481037/5000000000) (imul_nn (7922687459/10000000000) (7922858597/10000000000) pt25.1 hd2.1 (by norm_num)) (imul_px (-40103477/10000000000) (40103477/10000000000) pt25.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (756161777/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (615357553/1000000000) := sin_encl2 _ (21/32) (iadd (756161777/1250000000) (615357553/1000000000) (imul_nn (244054759/400000000) (6101500771/10000000000) pt25.2 hd2.1 (by norm_num)) (imul_px (-52074759/10000000000) (52074759/10000000000) pt25.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (40805807/78125000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5391943769/10000000000) := imul_nn (40805807/78125000) (5391943769/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1002093051/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4166757663/10000000000) := imul_nn (1002093051/2500000000) (4166757663/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (118930807/78125000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15391943769/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1002093051/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4166757663/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (269885/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (275395/262144) := imul_nn (269885/262144) (275395/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1065/1024) (2755/262144) (by norm_num) hx3
  have hc3 : (4970949777/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1030500413/2000000000) := cos_encl2 _ (1065/1024) (isub (4970949777/10000000000) (1030500413/2000000000) (imul_nn (101231723/200000000) (1265466423/2500000000) pt26.1 hd3.1 (by norm_num)) (imul_px (-90636373/10000000000) (90636373/10000000000) pt26.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1071320763/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8677437641/10000000000) := sin_encl2 _ (1065/1024) (iadd (1071320763/1250000000) (8677437641/10000000000) (imul_nn (1077970467/1250000000) (8624240009/10000000000) pt26.2 hd3.1 (by norm_num)) (imul_px (-831213/156250000) (831213/156250000) pt26.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (323637271/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2777394729/10000000000) := imul_nn (323637271/1250000000) (2777394729/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1115985777/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (467746917/1000000000) := imul_nn (1115985777/2500000000) (467746917/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (2226530183/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9084669249/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (529519707/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8844226833/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1362473/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1390039/1048576) := imul_nn (1362473/1048576) (1390039/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (21/16) (13783/1048576) (by norm_num) hx4
  have hc4 : (48540651/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (67035553/250000000) := cos_encl2 _ (21/16) (isub (48540651/200000000) (67035553/250000000) (imul_nn (2554117001/10000000000) (2554337669/10000000000) pt27.1 hd4.1 (by norm_num)) (imul_px (-127084451/10000000000) (127084451/10000000000) pt27.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9633854861/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9701841041/10000000000) := sin_encl2 _ (21/16) (iadd (9633854861/10000000000) (9701841041/10000000000) (imul_nn (1933486067/2000000000) (9668265567/10000000000) pt27.2 hd4.1 (by norm_num)) (imul_px (-16787737/5000000000) (16787737/5000000000) pt27.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1065619933/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (122943787/1000000000) := imul_nn (1065619933/10000000000) (122943787/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4229868189/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1112078801/2500000000) := imul_nn (4229868189/10000000000) (1112078801/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (18877861397/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1212423523/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (12702183501/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13292542037/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1582119/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1613785/1048576) := imul_nn (1582119/1048576) (1613785/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3121/2048) (15833/1048576) (by norm_num) hx5
  have hc5 : (15882551/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (619363291/10000000000) := cos_encl2 _ (3121/2048) (isub (15882551/500000000) (619363291/10000000000) (imul_nn (468480449/10000000000) (234266931/5000000000) pt28.1 hd5.1 (by norm_num)) (imul_px (-150829429/10000000000) (150829429/10000000000) pt28.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2495201101/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (999609241/1000000000) := sin_encl2 _ (3121/2048) (iadd (2495201101/2500000000) (999609241/1000000000) (imul_nn (9987879043/10000000000) (9989017771/10000000000) pt28.2 hd5.1 (by norm_num)) (imul_px (-7074639/10000000000) (7074639/10000000000) pt28.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (122162139/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (50096221/2000000000) := imul_nn (122162139/10000000000) (50096221/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (119950467/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (101064767/250000000) := imul_nn (119950467/312500000) (101064767/250000000) hp5 hs5 (by norm_num)
  have hS5 : (1187501471/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19649257473/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3308119689/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17335132717/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-1719310029/2000000000) (-7718759561/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (7753405521/5000000000) (16576720661/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (122162139/2000000000) (50096221/400000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (940133949/1250000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (80882933/80000000) := iadd (940133949/1250000000) (80882933/80000000) (iadd (6910260897/10000000000) (88579611/100000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3562504413/2000000000) (18789602459/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-1896030141/2500000000) (-3359809059/5000000000) hM hI5 (by norm_num)
  have f3 := icmul (119950467/62500000) (101064767/50000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (4319186783/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (7181648303/10000000000) := isub (4319186783/10000000000) (7181648303/10000000000) (isub (24532140183/10000000000) (26373723023/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (940133949/1250000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4319186783/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (9/16) (19/32) (153/160) (6784993/16777216) (940133949/1250000000) (4319186783/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (153/160) ≤ t) (h4 : t ≤ (39/40)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (153/160) ≤ t ∧ t ≤ (39/40) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (695019/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (708885/1048576) := imul_nn (695019/1048576) (708885/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1371/2048) (6933/1048576) (by norm_num) hx2
  have hc2 : (7800532157/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3941380923/5000000000) := cos_encl2 _ (1371/2048) (isub (7800532157/10000000000) (3941380923/5000000000) (imul_nn (3920780649/5000000000) (1568346541/2000000000) pt29.1 hd2.1 (by norm_num)) (imul_px (-41029141/10000000000) (41029141/10000000000) pt29.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6153435463/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6257267417/10000000000) := sin_encl2 _ (1371/2048) (iadd (6153435463/10000000000) (6257267417/10000000000) (imul_nn (310264181/500000000) (310270963/500000000) pt29.2 hd2.1 (by norm_num)) (imul_px (-51848157/10000000000) (51848157/10000000000) pt29.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2584387133/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2668818979/5000000000) := imul_nn (2584387133/5000000000) (2668818979/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (815475617/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1059242583/2500000000) := imul_nn (815475617/2000000000) (1059242583/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (7584387133/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7668818979/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (815475617/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1059242583/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1101579/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1123573/1048576) := imul_nn (1101579/1048576) (1123573/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2173/2048) (10997/1048576) (by norm_num) hx3
  have hc3 : (1196969451/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4971229757/10000000000) := cos_encl2 _ (2173/2048) (isub (1196969451/2500000000) (4971229757/10000000000) (imul_nn (2439709801/5000000000) (4879687959/10000000000) pt30.1 hd3.1 (by norm_num)) (imul_px (-45770899/5000000000) (45770899/5000000000) pt30.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (867695471/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4389893371/5000000000) := sin_encl2 _ (2173/2048) (iadd (867695471/1000000000) (4389893371/5000000000) (imul_nn (8728130713/10000000000) (8728610739/10000000000) pt30.2 hd3.1 (by norm_num)) (imul_px (-51176003/10000000000) (51176003/10000000000) pt30.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (498749181/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (535936411/2000000000) := imul_nn (498749181/2000000000) (535936411/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1129838791/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4621718/9765625) := imul_nn (1129838791/2500000000) (4621718/9765625) hp3 hs3 (by norm_num)
  have hS3 : (17662520171/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18017320013/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8596733249/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2242402391/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (695019/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (708885/524288) := imul_nn (695019/524288) (708885/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1371/1024) (6933/524288) (by norm_num) hx4
  have hc4 : (542414393/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (303406273/1250000000) := cos_encl2 _ (1371/1024) (isub (542414393/2500000000) (303406273/1250000000) (imul_nn (2298353393/10000000000) (2298554363/10000000000) pt31.1 hd4.1 (by norm_num)) (imul_px (-128695821/10000000000) (128695821/10000000000) pt31.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9701001641/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1952528621/2000000000) := sin_encl2 _ (1371/1024) (iadd (9701001641/10000000000) (1952528621/2000000000) (imul_nn (1946279383/2000000000) (9732247831/10000000000) pt31.2 hd4.1 (by norm_num)) (imul_px (-15197637/5000000000) (15197637/5000000000) pt31.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (952616131/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (222579897/2000000000) := imul_nn (952616131/10000000000) (222579897/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4259349849/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4476193083/10000000000) := imul_nn (4259349849/10000000000) (4476193083/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9307568151/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9565109749/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6428041549/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13445802647/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (201723/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (205701/131072) := imul_nn (201723/131072) (205701/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3183/2048) (1989/131072) (by norm_num) hx5
  have hc5 : (14216593/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (317691219/10000000000) := cos_encl2 _ (3183/2048) (isub (14216593/10000000000) (317691219/10000000000) (imul_nn (165944351/10000000000) (165963461/10000000000) pt32.1 hd5.1 (by norm_num)) (imul_px (-75863879/5000000000) (75863879/5000000000) pt32.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2498738253/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (5000570593/5000000000) := sin_encl2 _ (3183/2048) (iadd (2498738253/2500000000) (5000570593/5000000000) (imul_nn (4998735743/5000000000) (1249827839/1250000000) pt32.2 hd5.1 (by norm_num)) (imul_px (-1259237/5000000000) (1259237/5000000000) pt32.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (5467413/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (128479761/10000000000) := imul_nn (5467413/10000000000) (128479761/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3843856211/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4044632491/10000000000) := imul_nn (3843856211/10000000000) (4044632491/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3724120743/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19258699259/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (16699939309/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8745217569/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp34 rp35 h1 h2
  have hx6 : (1796205/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1831827/1048576) := imul_nn (1796205/1048576) (1831827/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3543/2048) (17811/1048576) (by norm_num) hx6
  have hc6 : (-10955241/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-177148387/1250000000) := cos_encl2 _ (3543/2048) (isub (-10955241/62500000) (-177148387/1250000000) (imul_py (-396281791/2500000000) (-396224623/2500000000) pt33.1 hd6.1 (by norm_num)) (imul_px (-41927849/2500000000) (41927849/2500000000) pt33.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9845220193/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (123756177/125000000) := sin_encl2 _ (3543/2048) (iadd (9845220193/10000000000) (123756177/125000000) (imul_nn (4936072497/5000000000) (9873569359/10000000000) pt33.2 hd6.1 (by norm_num)) (imul_nx (-26924801/10000000000) (26924801/10000000000) pt33.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-639782017/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-489102331/10000000000) := imul_px (-639782017/10000000000) (-489102331/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (212362581/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3613657449/10000000000) := imul_nn (212362581/625000000) (3613657449/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (8990410849/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (36659369/19531250) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4019548121/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21104092587/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-256615583/312500000) (-3652354407/5000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (19218464453/10000000000) (20576490273/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-1919346051/5000000000) (-1467306993/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (1433614739/2000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (10337167473/10000000000) := iadd (1433614739/2000000000) (10337167473/10000000000) (iadd (11006765797/10000000000) (13271781459/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4298540187/2500000000) (3660071401/2000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-9233040507/10000000000) (-102058839/125000000) hM hI6 (by norm_num)
  have f3 := icmul (637087743/312500000) (10840972347/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (1838461587/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (893323717/1250000000) := isub (1838461587/5000000000) (893323717/1250000000) (isub (6339716967/2500000000) (3441674689/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1433614739/2000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1838461587/5000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (9/16) (19/32) (39/40) (6123645/16777216) (1433614739/2000000000) (1838461587/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (15/16) ≤ t) (h4 : t ≤ (39/40)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (15/16) ≤ t ∧ t ≤ (39/40) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp17 rp18 h1 h2
  have hx2 : (85115/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88581/131072) := imul_nn (85115/131072) (88581/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1357/2048) (1733/131072) (by norm_num) hx2
  have hc2 : (7801944121/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3982652393/5000000000) := cos_encl2 _ (1357/2048) (isub (7801944121/10000000000) (3982652393/5000000000) (imul_nn (1576655979/2000000000) (1970992253/2500000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-40667887/5000000000) (40667887/5000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6046891597/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6255908889/10000000000) := sin_encl2 _ (1357/2048) (iadd (6046891597/10000000000) (6255908889/10000000000) (imul_nn (24027857/39062500) (3075834547/5000000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-20847959/2000000000) (20847959/2000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5058933631/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5277957977/10000000000) := imul_nn (5058933631/10000000000) (5277957977/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3920923143/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (64770011/156250000) := imul_nn (3920923143/10000000000) (64770011/156250000) hp2 hs2 (by norm_num)
  have hS2 : (15058933631/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15277957977/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3920923143/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (64770011/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp20 rp21 h1 h2
  have hx3 : (1079979/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1123669/1048576) := imul_nn (1079979/1048576) (1123669/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (269/256) (21845/1048576) (by norm_num) hx3
  have hc3 : (2393531289/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2574861781/5000000000) := cos_encl2 _ (269/256) (isub (2393531289/5000000000) (2574861781/5000000000) (imul_nn (2483926961/5000000000) (2484466109/5000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-11299459/625000000) (11299459/625000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (342908633/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (351265389/400000000) := sin_encl2 _ (269/256) (iadd (342908633/400000000) (351265389/400000000) (imul_nn (8676233667/10000000000) (8678116883/10000000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-51758921/5000000000) (51758921/5000000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2409173999/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2682213273/10000000000) := imul_nn (2409173999/10000000000) (2682213273/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2157185511/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (182955197/400000000) := imul_nn (2157185511/5000000000) (182955197/400000000) hp3 hs3 (by norm_num)
  have hS3 : (1746810763/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (14368137/8000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1647058833/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8719160629/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp23 rp24 h1 h2
  have hx4 : (681391/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (708689/524288) := imul_nn (681391/524288) (708689/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2715/2048) (13649/524288) (by norm_num) hx4
  have hc4 : (2173281953/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2679209523/10000000000) := cos_encl2 _ (2715/2048) (isub (2173281953/10000000000) (2679209523/10000000000) (imul_nn (1212917289/5000000000) (1213328449/5000000000) pt38.1 hd4.1 (by norm_num)) (imul_px (-2020421/80000000) (2020421/80000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (963463821/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9764273881/10000000000) := sin_encl2 _ (2715/2048) (iadd (963463821/1000000000) (9764273881/10000000000) (imul_nn (1212226543/1250000000) (9701099747/10000000000) pt38.2 hd4.1 (by norm_num)) (imul_px (-31587067/5000000000) (31587067/5000000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (913752191/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (294085571/2500000000) := imul_nn (913752191/10000000000) (294085571/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (405086499/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4287133253/10000000000) := imul_nn (405086499/1000000000) (4287133253/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18381859821/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9568256767/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2457231831/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6503146941/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5 : (1582141/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1645507/1048576) := imul_nn (1582141/1048576) (1645507/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (197/128) (31683/1048576) (by norm_num) hx5
  have hc5 : (3027933/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (619285517/10000000000) := cos_encl2 _ (197/128) (isub (3027933/2000000000) (619285517/10000000000) (imul_nn (317140173/10000000000) (317285009/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-75500127/2500000000) (75500127/2500000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9980815879/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2000910419/2000000000) := sin_encl2 _ (197/128) (iadd (9980815879/10000000000) (2000910419/2000000000) (imul_nn (999040273/1000000000) (2498741311/2500000000) pt39.2 hd5.1 (by norm_num)) (imul_px (-9586851/10000000000) (9586851/10000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1384203/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (47632967/2000000000) := imul_nn (1384203/2500000000) (47632967/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (3650140891/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3847550807/10000000000) := imul_nn (3650140891/10000000000) (3847550807/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (18387396633/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19374678369/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7968150023/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16853844689/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-491935193/625000000) (-6895273737/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (14940281293/10000000000) (4108124643/2500000000) hT hI5 (by norm_num)
  have e3 := icmul (1384203/500000000) (47632967/400000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (1419400453/2000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (1072804901/1000000000) := iadd (1419400453/2000000000) (1072804901/1000000000) (iadd (1413863641/2000000000) (1907444967/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17238184343/10000000000) (1889031141/1000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-1369374881/2000000000) (-5976112517/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (3650140891/2000000000) (3847550807/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (159061713/400000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (93581017/125000000) := isub (159061713/400000000) (93581017/125000000) (isub (1160714843/500000000) (5147437163/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1419400453/2000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (159061713/400000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (19/32) (5/8) (39/40) (3226091/8388608) (1419400453/2000000000) (159061713/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (9/10) ≤ t) (h4 : t ≤ (39/40)) : ZC σ t := by
  rcases le_total t (15/16) with g1 | g1
  · 
    rcases le_total σ (19/32) with g2 | g2
    · 
      rcases le_total t (147/160) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (19/32) with g4 | g4
    · 
      rcases le_total t (153/160) with g5 | g5
      · 
        exact bx3 σ t h1 g4 g1 g5
      · 
        exact bx4 σ t h1 g4 g5 h4
    · 
      exact bx5 σ t g4 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (9/16) ≤ s.re → s.re ≤ (5/8) → (9/10) ≤ |s.im| → |s.im| ≤ (39/40) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c23
end EM

#print axioms EM.RB_T120_c23.zeta_ne_zero_rect
