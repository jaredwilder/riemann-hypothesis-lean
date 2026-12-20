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

namespace RB_kk_a90_T6_c32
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

theorem pt0 : ((-6216934401/10000000000) ≤ Real.cos (4591/2048) ∧ Real.cos (4591/2048) ≤ (-242849/390625)) ∧ ((979075829/1250000000) ≤ Real.sin (4591/2048) ∧ Real.sin (4591/2048) ≤ (7832606633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (8684429/16777216) ≤ (((2:ℕ)):ℝ)^(-((19/20):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/20) 19 20 (8684429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (4495345/8388608) :=
  rpow_hi 2 (by norm_num) (9/10) 18 20 (4495345/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1832939741/2000000000) ≤ Real.cos (7277/2048) ∧ Real.cos (7277/2048) ≤ (-572793669/625000000)) ∧ ((-250064817/625000000) ≤ Real.sin (7277/2048) ∧ Real.sin (7277/2048) ≤ (-4001037071/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (5908191/16777216) ≤ (((3:ℕ)):ℝ)^(-((19/20):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/20) 19 20 (5908191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (780227/2097152) :=
  rpow_hi 3 (by norm_num) (9/10) 18 20 (780227/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-2265189709/10000000000) ≤ Real.cos (9183/2048) ∧ Real.cos (9183/2048) ≤ (-566297427/2500000000)) ∧ ((-1948013507/2000000000) ≤ Real.sin (9183/2048) ∧ Real.sin (9183/2048) ≤ (-4870033767/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4495341/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/20):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/20) 19 20 (4495341/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (4817993/16777216) :=
  rpow_hi 4 (by norm_num) (9/10) 18 20 (4817993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((4734270549/10000000000) ≤ Real.cos (10661/2048) ∧ Real.cos (10661/2048) ≤ (94685411/200000000)) ∧ ((-8808330283/10000000000) ≤ Real.sin (10661/2048) ∧ Real.sin (10661/2048) ≤ (-4404165141/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3636621/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/20):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/20) 19 20 (3636621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1970685/8388608) :=
  rpow_hi 5 (by norm_num) (9/10) 18 20 (1970685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1766755491/2000000000) ≤ Real.cos (11869/2048) ∧ Real.cos (11869/2048) ≤ (552111091/625000000)) ∧ ((-1171654169/2500000000) ≤ Real.sin (11869/2048) ∧ Real.sin (11869/2048) ≤ (-187464667/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (1529135/8388608) ≤ (((6:ℕ)):ℝ)^(-((19/20):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/20) 19 20 (1529135/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (3344907/16777216) :=
  rpow_hi 6 (by norm_num) (9/10) 18 20 (3344907/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((9999421117/10000000000) ≤ Real.cos (6445/1024) ∧ Real.cos (6445/1024) ≤ (4999710559/5000000000)) ∧ ((13449747/1250000000) ≤ Real.sin (6445/1024) ∧ Real.sin (6445/1024) ≤ (107597977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2641657/16777216) ≤ (((7:ℕ)):ℝ)^(-((19/20):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/20) 19 20 (2641657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1455801/8388608) :=
  rpow_hi 7 (by norm_num) (9/10) 18 20 (1455801/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((9037265339/10000000000) ≤ Real.cos (6887/1024) ∧ Real.cos (6887/1024) ≤ (451863267/500000000)) ∧ ((4281102099/10000000000) ≤ Real.sin (6887/1024) ∧ Real.sin (6887/1024) ≤ (42811021/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2326933/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/20):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/20) 19 20 (2326933/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (2581899/16777216) :=
  rpow_hi 8 (by norm_num) (9/10) 18 20 (2581899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((679834047/1000000000) ≤ Real.cos (7277/1024) ∧ Real.cos (7277/1024) ≤ (6798340471/10000000000)) ∧ ((7333659853/10000000000) ≤ Real.sin (7277/1024) ∧ Real.sin (7277/1024) ≤ (3666829927/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1040301/8388608) ≤ (((9:ℕ)):ℝ)^(-((19/20):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/20) 19 20 (1040301/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (2322213/16777216) :=
  rpow_hi 9 (by norm_num) (9/10) 18 20 (2322213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1977976837/5000000000) ≤ Real.cos (3813/512) ∧ Real.cos (3813/512) ≤ (158238147/400000000)) ∧ ((1836849809/2000000000) ≤ Real.sin (3813/512) ∧ Real.sin (3813/512) ≤ (4592124523/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (29413/262144) ≤ (((10:ℕ)):ℝ)^(-((19/20):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/20) 19 20 (29413/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (2112129/16777216) :=
  rpow_hi 10 (by norm_num) (9/10) 18 20 (2112129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((195929763/2000000000) ≤ Real.cos (3971/512) ∧ Real.cos (3971/512) ≤ (979648817/10000000000)) ∧ ((9951898723/10000000000) ≤ Real.sin (3971/512) ∧ Real.sin (3971/512) ≤ (2487974681/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (429869/4194304) ≤ (((11:ℕ)):ℝ)^(-((19/20):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/20) 19 20 (429869/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (969253/8388608) :=
  rpow_hi 11 (by norm_num) (9/10) 18 20 (969253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-182105901/1000000000) ≤ Real.cos (4115/512) ∧ Real.cos (4115/512) ≤ (-1821059009/10000000000)) ∧ ((614549327/625000000) ≤ Real.sin (4115/512) ∧ Real.sin (4115/512) ≤ (9832789233/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1583059/16777216) ≤ (((12:ℕ)):ℝ)^(-((19/20):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/20) 19 20 (1583059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1792493/16777216) :=
  rpow_hi 12 (by norm_num) (9/10) 18 20 (1792493/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-534591141/1250000000) ≤ Real.cos (8495/1024) ∧ Real.cos (8495/1024) ≤ (-2138364563/5000000000)) ∧ ((9039335593/10000000000) ≤ Real.sin (8495/1024) ∧ Real.sin (8495/1024) ≤ (4519667797/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1467145/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/20):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/20) 19 20 (1467145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (833953/8388608) :=
  rpow_hi 13 (by norm_num) (9/10) 18 20 (833953/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-6300851777/10000000000) ≤ Real.cos (17481/2048) ∧ Real.cos (17481/2048) ≤ (-252034071/400000000)) ∧ ((3882630129/5000000000) ≤ Real.sin (17481/2048) ∧ Real.sin (17481/2048) ≤ (388263013/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (683703/8388608) ≤ (((14:ℕ)):ℝ)^(-((19/20):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/20) 19 20 (683703/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (780145/8388608) :=
  rpow_hi 14 (by norm_num) (9/10) 18 20 (780145/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-49144137/62500000) ≤ Real.cos (8969/1024) ∧ Real.cos (8969/1024) ≤ (-1965765479/2500000000)) ∧ ((6178370113/10000000000) ≤ Real.sin (8969/1024) ∧ Real.sin (8969/1024) ≤ (6178370117/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (80041/1048576) ≤ (((15:ℕ)):ℝ)^(-((19/20):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/20) 19 20 (80041/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1466353/16777216) :=
  rpow_hi 15 (by norm_num) (9/10) 18 20 (1466353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-4486891561/5000000000) ≤ Real.cos (9183/1024) ∧ Real.cos (9183/1024) ≤ (-1794756623/2000000000)) ∧ ((275788759/625000000) ≤ Real.sin (9183/1024) ∧ Real.sin (9183/1024) ≤ (551577519/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (1204495/16777216) ≤ (((16:ℕ)):ℝ)^(-((19/20):ℝ)) :=
  rpow_lo 16 (by norm_num) (19/20) 19 20 (1204495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1383607/16777216) :=
  rpow_hi 16 (by norm_num) (9/10) 18 20 (1383607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1932159641/2000000000) ≤ Real.cos (18767/2048) ∧ Real.cos (18767/2048) ≤ (-966079819/1000000000)) ∧ ((2582436487/10000000000) ≤ Real.sin (18767/2048) ∧ Real.sin (18767/2048) ≤ (2582436503/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (284271/4194304) ≤ (((17:ℕ)):ℝ)^(-((19/20):ℝ)) :=
  rpow_lo 17 (by norm_num) (19/20) 19 20 (284271/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1310137/16777216) :=
  rpow_hi 17 (by norm_num) (9/10) 18 20 (1310137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-2492755903/2500000000) ≤ Real.cos (9573/1024) ∧ Real.cos (9573/1024) ≤ (-9971023577/10000000000)) ∧ ((760715851/10000000000) ≤ Real.sin (9573/1024) ∧ Real.sin (9573/1024) ≤ (152143177/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (538493/8388608) ≤ (((18:ℕ)):ℝ)^(-((19/20):ℝ)) :=
  rpow_lo 18 (by norm_num) (19/20) 19 20 (538493/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (311111/4194304) :=
  rpow_hi 18 (by norm_num) (9/10) 18 20 (311111/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (9/10) ≤ σ) (h2 : σ ≤ (19/20)) (h3 : (51/16) ≤ t) (h4 : t ≤ (105/32)) : ZC σ t := by
  refine ⟨18, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (51/16) ≤ t ∧ t ≤ (105/32) := ⟨h3, h4⟩
  have hM : (-1/10) ≤ σ - 1 ∧ σ - 1 ≤ (-1/20) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (8684429/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4495345/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (1158157/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1192435/524288) := imul_nn (1158157/524288) (1192435/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (4591/2048) (17139/524288) (by norm_num) hx2
  have hc2 : (-647298269/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-148939107/250000000) := cos_encl2 _ (4591/2048) (isub (-647298269/1000000000) (-148939107/250000000) (imul_py (-6216934401/10000000000) (-6213612569/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-256048289/10000000000) (256048289/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (762518963/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (8035838519/10000000000) := sin_encl2 _ (4591/2048) (iadd (762518963/1000000000) (8035838519/10000000000) (imul_nn (1957105379/2500000000) (7832606633/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-101615943/5000000000) (101615943/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-3468786523/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1541913867/5000000000) := imul_px (-3468786523/10000000000) (-1541913867/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (493380561/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4306300463/10000000000) := imul_nn (493380561/1250000000) (4306300463/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (6531213477/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3458086133/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (493380561/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4306300463/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5908191/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (780227/2097152) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1835859/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1889965/524288) := imul_nn (1835859/524288) (1889965/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (7277/2048) (27053/524288) (by norm_num) hx3
  have hc3 : (-2342787557/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2236511659/2500000000) := cos_encl2 _ (7277/2048) (isub (-2342787557/2500000000) (-2236511659/2500000000) (imul_py (-1832939741/2000000000) (-9152498159/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-206451523/10000000000) (206451523/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (-4473930967/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1761408389/5000000000) := sin_encl2 _ (7277/2048) (iadd (-4473930967/10000000000) (-1761408389/5000000000) (imul_py (-250064817/625000000) (-3995710673/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-94578779/2000000000) (94578779/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (-697290843/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3150400651/10000000000) := imul_px (-697290843/2000000000) (-3150400651/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-41612169/250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1240579747/10000000000) := imul_px (-41612169/250000000) (-1240579747/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1522379631/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (753154323/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (71329929/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (766430179/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4495341/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4817993/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (4633461/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (4769931/1048576) := imul_nn (4633461/1048576) (4769931/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (9183/2048) (68235/1048576) (by norm_num) hx4
  have hc4 : (-2899014543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1626568763/10000000000) := cos_encl2 _ (9183/2048) (isub (-2899014543/10000000000) (-1626568763/10000000000) (imul_py (-2265189709/10000000000) (-2260393597/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-316912417/5000000000) (316912417/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (-308983513/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-299126247/312500000) := sin_encl2 _ (9183/2048) (iadd (-308983513/312500000) (-299126247/312500000) (imul_py (-1948013507/2000000000) (-1943888957/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-147404881/10000000000) (147404881/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-83252381/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-108957011/2500000000) := imul_px (-83252381/1000000000) (-108957011/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-2839432531/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-512952607/2000000000) := imul_px (-2839432531/10000000000) (-512952607/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (553058863/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3329943571/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-556874803/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (500957681/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3636621/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1970685/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (2689641/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2768791/524288) := imul_nn (2689641/524288) (2768791/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (10661/2048) (39575/524288) (by norm_num) hx5
  have hc5 : (4055901213/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (5399152583/10000000000) := cos_encl2 _ (10661/2048) (isub (4055901213/10000000000) (5399152583/10000000000) (imul_nn (2360391623/5000000000) (94685411/200000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-664882033/10000000000) (664882033/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (-9165688753/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8425878059/10000000000) := sin_encl2 _ (10661/2048) (iadd (-9165688753/10000000000) (-8425878059/10000000000) (imul_py (-8808330283/10000000000) (-8783236529/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-35735847/1000000000) (35735847/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (87915513/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1268390299/10000000000) := imul_nn (87915513/1000000000) (1268390299/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2153239887/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1826389139/10000000000) := imul_px (-2153239887/10000000000) (-1826389139/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1545695291/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (459833387/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-271011469/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-662715729/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1529135/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3344907/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2994331/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (3082597/524288) := imul_nn (2994331/524288) (3082597/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (11869/2048) (44133/524288) (by norm_num) hx6
  have hc6 : (8407974983/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9228282869/10000000000) := cos_encl2 _ (11869/2048) (isub (8407974983/10000000000) (9228282869/10000000000) (imul_nn (2200620099/2500000000) (552111091/625000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-394505413/10000000000) (394505413/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (-5430217713/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3926411493/10000000000) := sin_encl2 _ (11869/2048) (iadd (-5430217713/10000000000) (-3926411493/10000000000) (imul_py (-1171654169/2500000000) (-467001253/1000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-743601037/10000000000) (743601037/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (1532665351/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1839861153/10000000000) := imul_nn (1532665351/10000000000) (1839861153/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1082633331/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-89466769/1250000000) := imul_px (-1082633331/10000000000) (-89466769/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (4624055933/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6438195023/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3792748021/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-204116561/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2641657/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1455801/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (6503885/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6695475/1048576) := imul_nn (6503885/1048576) (6695475/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (6445/1024) (95795/1048576) (by norm_num) hx7
  have hc7 : (124348287/125000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2502312743/2500000000) := cos_encl2 _ (6445/1024) (isub (124348287/125000000) (2502312743/2500000000) (imul_nn (4978846407/5000000000) (4999710559/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-4914927/5000000000) (4914927/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (-403185233/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (255279351/2500000000) := sin_encl2 _ (6445/1024) (iadd (-403185233/5000000000) (255279351/2500000000) (imul_nn (107148961/10000000000) (107597977/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-913519427/10000000000) (913519427/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (1566341031/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (173705549/1000000000) := imul_nn (1566341031/10000000000) (173705549/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (-27988313/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (177209823/10000000000) := imul_px (-27988313/2000000000) (177209823/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1547599241/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8175250513/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1966344793/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1863955787/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2326933/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2581899/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (3474983/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (3577305/524288) := imul_nn (3474983/524288) (3577305/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (6887/1024) (51161/524288) (by norm_num) hx8
  have hc8 : (8576480003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (9455023261/10000000000) := cos_encl2 _ (6887/1024) (isub (8576480003/10000000000) (9455023261/10000000000) (imul_nn (2248559481/2500000000) (451863267/500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-417757921/10000000000) (417757921/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (844711527/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1290743823/2500000000) := sin_encl2 _ (6887/1024) (iadd (844711527/2500000000) (1290743823/2500000000) (imul_nn (42607193/100000000) (42811021/100000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-110234149/1250000000) (110234149/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (594761799/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (181882941/1250000000) := imul_nn (594761799/5000000000) (181882941/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (46863249/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (794546649/10000000000) := imul_nn (46863249/1000000000) (794546649/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3689960281/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9630314041/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-433007137/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-534704569/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1040301/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2322213/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (7343437/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7559859/1048576) := imul_nn (7343437/1048576) (7559859/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (7277/1024) (108211/1048576) (by norm_num) hx9
  have hc9 : (6005320451/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3777579939/5000000000) := cos_encl2 _ (7277/1024) (isub (6005320451/10000000000) (3777579939/5000000000) (imul_nn (3381069929/5000000000) (6798340471/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-756819407/10000000000) (756819407/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3296516609/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (502202209/625000000) := sin_encl2 _ (7277/1024) (iadd (3296516609/5000000000) (502202209/625000000) (imul_nn (1823652177/2500000000) (3666829927/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-70157549/1000000000) (70157549/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (372370533/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (209149009/2000000000) := imul_nn (372370533/5000000000) (209149009/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (817625409/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1112194537/10000000000) := imul_nn (817625409/10000000000) (1112194537/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2031165407/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5338029543/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2646431687/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (42785399/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (29413/262144) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2112129/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (7695681/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (7922367/1048576) := imul_nn (7695681/1048576) (7922367/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (3813/512) (113343/1048576) (by norm_num) hx10
  have hc10 : (2940096419/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4948700353/10000000000) := cos_encl2 _ (3813/512) (isub (2940096419/10000000000) (4948700353/10000000000) (imul_nn (3932843097/10000000000) (158238147/400000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-496373339/5000000000) (496373339/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (8702986741/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (961185721/1000000000) := sin_encl2 _ (3813/512) (iadd (8702986741/10000000000) (961185721/1000000000) (imul_nn (1826118981/2000000000) (4592124523/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-106902041/2500000000) (106902041/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (82470947/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (623005243/10000000000) := imul_nn (82470947/2500000000) (623005243/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (488244913/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (242012529/2000000000) := imul_nn (488244913/5000000000) (242012529/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1056818177/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (11299064329/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1669941861/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (313212011/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (429869/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (969253/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (8014571/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8250645/1048576) := imul_nn (8014571/1048576) (8250645/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (3971/512) (118037/1048576) (by norm_num) hx11
  have hc11 : (-29366393/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (419984533/2000000000) := cos_encl2 _ (3971/512) (isub (-29366393/2000000000) (419984533/2000000000) (imul_nn (973441883/10000000000) (979648817/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-140034231/1250000000) (140034231/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2444641701/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1006217667/1000000000) := sin_encl2 _ (3971/512) (iadd (2444641701/2500000000) (1006217667/1000000000) (imul_nn (39555379/40000000) (2487974681/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-55138973/5000000000) (55138973/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-16965547/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (30329173/1250000000) := imul_px (-16965547/10000000000) (30329173/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (250548287/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (232524751/2000000000) := imul_nn (250548287/2500000000) (232524751/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (8437579869/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (11541697713/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-667748713/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2415471799/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1583059/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1792493/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (4152685/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (4274835/524288) := imul_nn (4152685/524288) (4274835/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (4115/512) (61075/524288) (by norm_num) hx12
  have hc12 : (-593298717/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-663268341/10000000000) := cos_encl2 _ (4115/512) (isub (-593298717/2000000000) (-663268341/10000000000) (imul_py (-182105901/1000000000) (-452175729/2500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-45817383/400000000) (45817383/400000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2388483769/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (10044926797/10000000000) := sin_encl2 _ (4115/512) (iadd (2388483769/2500000000) (10044926797/10000000000) (imul_nn (30518977/31250000) (9832789233/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-53034391/2500000000) (53034391/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-31694287/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-31292227/5000000000) := imul_px (-31694287/1000000000) (-31292227/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (450743523/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (536604553/5000000000) := imul_nn (450743523/5000000000) (536604553/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (8120636999/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (11479113259/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (233738333/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (697736181/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1467145/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (833953/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2143173/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2206267/262144) := imul_nn (2143173/262144) (2206267/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (8495/1024) (31547/262144) (by norm_num) hx13
  have hc13 : (-2682271577/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-24671459/78125000) := cos_encl2 _ (8495/1024) (isub (-2682271577/5000000000) (-24671459/78125000) (imul_py (-534591141/1250000000) (-2122880389/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-543907013/5000000000) (543907013/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (845920937/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (477700341/500000000) := sin_encl2 _ (8495/1024) (iadd (845920937/1000000000) (477700341/500000000) (imul_nn (2243470149/2500000000) (4519667797/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-257335613/5000000000) (257335613/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-533315761/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1380791/50000000) := imul_px (-533315761/10000000000) (-1380791/50000000) hp13 hc13 (by norm_num)
  have hi13 : (369873247/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (47490553/500000000) := imul_nn (369873247/5000000000) (47490553/500000000) hp13 hs13 (by norm_num)
  have hS13 : (3793660619/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (11202955059/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (973484827/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (887698393/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (683703/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (780145/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (8820497/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9080047/1048576) := imul_nn (8820497/1048576) (9080047/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (17481/2048) (129775/1048576) (by norm_num) hx14
  have hc14 : (-7261904339/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-5291543191/10000000000) := cos_encl2 _ (17481/2048) (isub (-7261904339/10000000000) (-5291543191/10000000000) (imul_py (-6300851777/10000000000) (-6252595753/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-480526281/5000000000) (480526281/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (865746999/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (8545073111/10000000000) := sin_encl2 _ (17481/2048) (iadd (865746999/1250000000) (8545073111/10000000000) (imul_nn (7705788843/10000000000) (388263013/500000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-779812851/10000000000) (779812851/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-337680481/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-431280607/10000000000) := imul_px (-337680481/5000000000) (-431280607/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (35280813/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (794696339/10000000000) := imul_nn (35280813/625000000) (794696339/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (1727990069/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (2692918613/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (307595567/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (327074269/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (80041/1048576) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1466353/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (4525543/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (4658713/524288) := imul_nn (4525543/524288) (4658713/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (8969/1024) (66585/524288) (by norm_num) hx15
  have hc15 : (-4323859961/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-7014991443/10000000000) := cos_encl2 _ (8969/1024) (isub (-4323859961/5000000000) (-7014991443/10000000000) (imul_py (-49144137/62500000) (-1559929889/2000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-392329001/5000000000) (392329001/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (5129928789/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (358849267/500000000) := sin_encl2 _ (8969/1024) (iadd (5129928789/10000000000) (358849267/500000000) (imul_nn (1532136003/2500000000) (6178370117/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-998615223/10000000000) (998615223/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-377911629/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-33467229/625000000) := imul_px (-377911629/5000000000) (-33467229/625000000) hp15 hc15 (by norm_num)
  have hi15 : (39158309/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (156819731/2500000000) := imul_nn (39158309/1000000000) (156819731/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (3078068509/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2559049697/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (77182437/400000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1465116807/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1204495/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1383607/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (9266923/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9539861/1048576) := imul_nn (9266923/1048576) (9539861/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (9183/1024) (136469/1048576) (by norm_num) hx16
  have hc16 : (-954807231/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1040436737/1250000000) := cos_encl2 _ (9183/1024) (isub (-954807231/1000000000) (-1040436737/1250000000) (imul_py (-4486891561/5000000000) (-2224445771/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-143572297/2500000000) (143572297/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (1603669183/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (348783183/625000000) := sin_encl2 _ (9183/1024) (iadd (1603669183/5000000000) (348783183/625000000) (imul_nn (2187624571/5000000000) (551577519/1250000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-145988847/1250000000) (145988847/1250000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-787423831/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-59757273/1000000000) := imul_px (-787423831/10000000000) (-59757273/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (57566509/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (460223059/10000000000) := imul_nn (57566509/2500000000) (460223059/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (5368713187/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4819313029/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (2159826961/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (6320690287/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (284271/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1310137/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (2367335/262144) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (2437017/262144) := imul_nn (2367335/262144) (2437017/262144) hT hL17 (by norm_num)
  have hd17 := dtrig _ (18767/2048) (34841/262144) (by norm_num) hx17
  have hc17 : (-5002012167/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-923224547/1000000000) := cos_encl2 _ (18767/2048) (isub (-5002012167/5000000000) (-923224547/1000000000) (imul_py (-1932159641/2000000000) (-9575471599/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-343226129/10000000000) (343226129/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (159453959/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (3866432591/10000000000) := sin_encl2 _ (18767/2048) (iadd (159453959/1250000000) (3866432591/10000000000) (imul_nn (31995347/125000000) (2582436503/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-160499511/1250000000) (160499511/1250000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-781216767/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-625719941/10000000000) := imul_px (-781216767/10000000000) (-625719941/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (43228279/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (30193069/1000000000) := imul_nn (43228279/5000000000) (30193069/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (229374821/500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (9012906117/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2246283519/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (6622620977/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (538493/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (311111/4194304) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (9660593/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (9944911/1048576) := imul_nn (9660593/1048576) (9944911/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (9573/1024) (142159/1048576) (by norm_num) hx18
  have hc18 : (-5037078221/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-391050253/400000000) := cos_encl2 _ (9573/1024) (isub (-5037078221/5000000000) (-391050253/400000000) (imul_py (-2492755903/2500000000) (-1975877831/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-10313283/1000000000) (10313283/1000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-149520157/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (211252133/1000000000) := sin_encl2 _ (9573/1024) (iadd (-149520157/2500000000) (211252133/1000000000) (imul_nn (753724817/10000000000) (152143177/2000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-270361089/2000000000) (270361089/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-373623477/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-627570819/10000000000) := imul_px (-373623477/5000000000) (-627570819/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-44362417/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (31339103/2000000000) := imul_px (-44362417/10000000000) (31339103/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (1920124733/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (4192667649/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1100960551/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1694829123/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-83853353/1000000000) (-192012473/10000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (877327939/1250000000) (278057903/125000000) hT hI18 (by norm_num)
  have e3 := icmul (-3362611293/2500000000) (-5648137371/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (-727035519/1000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (430253801/400000000) := iadd (-727035519/1000000000) (430253801/400000000) (iadd (3090044991/5000000000) (22052619767/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3060198793/2500000000) (27514381447/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-13558633/200000000) (-22019211/2000000000) hM hI18 (by norm_num)
  have f3 := icmul (-399261753/5000000000) (282051927/1000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (9530371957/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (28990836603/10000000000) := isub (9530371957/10000000000) (28990836603/10000000000) (isub (12350891227/10000000000) (28192313097/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (0)^2 ≤ PRe 18 σ t ^ 2 := sq_lo_zero
  have hdI : (9530371957/10000000000)^2 ≤ PIm 18 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 18 σ t (9/10) (19/20) (105/32) (311111/4194304) (0) (9530371957/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (9/10) ≤ σ) (h2 : σ ≤ (19/20)) (h3 : (51/16) ≤ t) (h4 : t ≤ (105/32)) : ZC σ t := by
  exact bx0 σ t h1 h2 h3 h4

theorem zeta_ne_zero_rect (s : ℂ) : (9/10) ≤ s.re → s.re ≤ (19/20) → (51/16) ≤ |s.im| → |s.im| ≤ (105/32) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_kk_a90_T6_c32
end EM

#print axioms EM.RB_kk_a90_T6_c32.zeta_ne_zero_rect
