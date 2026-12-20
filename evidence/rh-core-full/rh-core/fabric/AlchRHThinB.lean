import Mathlib

namespace DV
namespace EM
open Complex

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

end EM

open Complex

theorem zeta_growth_raw (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re := by
  have h := EM.zeta_euler_maclaurin 1 le_rfl s h0 h1
  have ht := EM.emTail_bound 1 le_rfl s h0 h1
  have he : EM.emTail 1 s = ∑' k : ℕ, EM.emD (((1:ℕ):ℝ) + k) s := rfl
  rw [h, ← he]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, Nat.cast_zero, zero_add,
    one_cpow, div_one] at ht ⊢
  simp only [Real.one_rpow, mul_one] at ht
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  calc ‖1 + 1 / (s - 1) - EM.emTail 1 s‖ ≤ ‖(1:ℂ)‖ + ‖1 / (s - 1)‖ + ‖EM.emTail 1 s‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re := by
        rw [norm_one, norm_div, norm_one]; linarith

theorem zeta_two_line_lower (γ : ℝ) :
    2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta (2 + (γ:ℂ) * I)‖ := by
  set s : ℂ := 2 + (γ:ℂ) * I with hsdef
  have hre : s.re = 2 := by simp [hsdef]
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow (s := s) (by rw [hre]; norm_num)
  have hnorm : ∀ n : ℕ, ‖1 / ((n:ℂ) + 1 + 1) ^ s‖ = 1 / ((n:ℝ) + 2) ^ (2:ℝ) := by
    intro n
    have : ((n:ℂ) + 1 + 1) = (((n:ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre]
  have hS : HasSum (fun n : ℕ => 1 / ((n:ℝ) + 2) ^ (2:ℝ)) (Real.pi ^ 2 / 6 - 1) := by
    have h2 := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 2] at h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one] at h2
    norm_num at h2
    convert h2 using 1
    funext n; rw [Real.rpow_two, one_div]
  have hsum : Summable (fun n : ℕ => 1 / ((n:ℂ) + 1 + 1) ^ s) := by
    refine Summable.of_norm ?_
    simp_rw [hnorm]; exact hS.summable
  have hsplit := hsum.tsum_eq_zero_add
  have hsum0 : Summable (fun n : ℕ => 1 / ((n:ℂ) + 1) ^ s) := by
    exact (summable_nat_add_iff 1).mp (by simpa using hsum)
  rw [hz, hsum0.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_cpow, div_one, Nat.cast_add, Nat.cast_one]
  have hb : ‖∑' n : ℕ, 1 / ((n:ℂ) + 1 + 1) ^ s‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    refine (norm_tsum_le_tsum_norm (by simp_rw [hnorm]; exact hS.summable)).trans (le_of_eq ?_)
    simp_rw [hnorm]; exact hS.tsum_eq
  have := norm_sub_norm_le (1:ℂ) (-(∑' n : ℕ, 1 / ((n:ℂ) + 1 + 1) ^ s))
  rw [norm_one, norm_neg, sub_neg_eq_add] at this
  linarith

noncomputable def gz : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

lemma gz_of_ne {z : ℂ} (h : z ≠ 1) : gz z = (z - 1) * riemannZeta z := by
  simp [gz, Function.update_of_ne h]

lemma gz_one : gz 1 = 1 := by simp [gz]

lemma gz_eventually {z : ℂ} (h : z ≠ 1) :
    gz =ᶠ[nhds z] (fun s => (s - 1) * riemannZeta s) := by
  filter_upwards [isOpen_compl_singleton.mem_nhds h] with w hw
  exact gz_of_ne hw

lemma gz_diffAt_ne {z : ℂ} (h : z ≠ 1) : DifferentiableAt ℂ gz z := by
  refine ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta h)).congr_of_eventuallyEq
    (gz_eventually h)

lemma gz_differentiable : Differentiable ℂ gz := by
  intro z
  by_cases h : z = 1
  · subst h
    have hc : ContinuousAt gz 1 := by
      unfold gz
      rw [continuousAt_update_same]
      exact riemannZeta_residue_one
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hc).differentiableAt
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact gz_diffAt_ne hw
  · exact gz_diffAt_ne h

lemma gz_logderiv {z : ℂ} (h : z ≠ 1) (hz : riemannZeta z ≠ 0) :
    -deriv gz z / gz z = -deriv riemannZeta z / riemannZeta z - 1 / (z - 1) := by
  rw [(gz_eventually h).deriv_eq, gz_of_ne h]
  have hd : deriv (fun s => (s - 1) * riemannZeta s) z = riemannZeta z + (z - 1) * deriv riemannZeta z := by
    have h0 : HasDerivAt (fun s : ℂ => s - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have := h0.mul (differentiableAt_riemannZeta h).hasDerivAt
    have h2 : HasDerivAt (fun s => (s - 1) * riemannZeta s)
        (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z := this
    rw [h2.deriv]; ring
  rw [hd]
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

lemma gz_zero {w : ℂ} (h : gz w = 0) : w ≠ 1 ∧ riemannZeta w = 0 := by
  have hw : w ≠ 1 := by rintro rfl; simp [gz_one] at h
  refine ⟨hw, ?_⟩
  rw [gz_of_ne hw] at h
  rcases mul_eq_zero.mp h with h' | h'
  · exact absurd (sub_eq_zero.mp h') hw
  · exact h'

noncomputable def zH (s : ℂ) : ℂ :=
  ((s - 1) * (completedRiemannZeta₀ s - 1 / s) + 1) / Complex.Gammaℝ s

lemma gammaR_diffAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gammaℝ s := by
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) s := by
    refine DifferentiableAt.comp (g := Complex.Gamma) (f := fun s : ℂ => s / 2) s ?_ (by fun_prop)
    refine Complex.differentiableAt_Gamma _ (fun m hm => ?_)
    have := congrArg Complex.re hm
    simp at this
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have e : Complex.Gammaℝ = fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) :=
    funext Complex.Gammaℝ_def
  rw [e]; exact h1.mul h2

lemma zH_diffOn : DifferentiableOn ℂ zH {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs'
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold zH
  refine DifferentiableAt.div ?_ (gammaR_diffAt hs') (Complex.Gammaℝ_ne_zero_of_re_pos hs')
  have := differentiable_completedZeta₀ s
  fun_prop (disch := exact hs0)

lemma zeta_eq_zH {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) : riemannZeta s = zH s / (s - 1) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hs1' : 1 - s ≠ 0 := by intro h; apply hs1; linear_combination -h
  rw [riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq, zH]
  field_simp
  ring

lemma zH_one : zH 1 = 1 := by simp [zH, Complex.Gammaℝ_one]

lemma zH_ne_zero_real {σ : ℝ} (h1 : 1 ≤ σ) : zH (σ:ℂ) ≠ 0 := by
  rcases h1.eq_or_lt with h | h
  · subst h; simp [zH_one]
  · intro hz
    have hre : 0 < ((σ:ℂ)).re := by simp; linarith
    have hne : (σ:ℂ) ≠ 1 := by
      intro e; have := congrArg Complex.re e; simp at this; linarith
    have := zeta_eq_zH hre hne
    rw [hz, zero_div] at this
    exact riemannZeta_ne_zero_of_one_le_re (s := (σ:ℂ)) (by simp; linarith) this

lemma zH_deriv_cont : ContinuousOn (deriv zH) {s : ℂ | 0 < s.re} := by
  have hop : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((zH_diffOn.analyticOnNhd hop).deriv).continuousOn

lemma neg_logderiv_eq {σ : ℝ} (h1 : 1 < σ) :
    -deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)
      = 1 / ((σ:ℂ) - 1) - deriv zH (σ:ℂ) / zH (σ:ℂ) := by
  have hre : 0 < ((σ:ℂ)).re := by simp; linarith
  have hne : (σ:ℂ) - 1 ≠ 0 := by
    intro e; have := congrArg Complex.re e; simp at this; linarith
  have hzH : zH (σ:ℂ) ≠ 0 := zH_ne_zero_real h1.le
  have hU : {s : ℂ | 0 < s.re ∧ s ≠ 1} ∈ nhds (σ:ℂ) := by
    have o1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have o2 : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    exact (o1.inter o2).mem_nhds ⟨hre, by intro e; have := congrArg Complex.re e; simp at this; linarith⟩
  have hev : riemannZeta =ᶠ[nhds (σ:ℂ)] fun s => zH s / (s - 1) := by
    filter_upwards [hU] with s hs using zeta_eq_zH hs.1 hs.2
  have hd : DifferentiableAt ℂ zH (σ:ℂ) := zH_diffOn.differentiableAt (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hre)
  have hder : HasDerivAt (fun s => zH s / (s - 1))
      ((deriv zH (σ:ℂ) * ((σ:ℂ) - 1) - zH (σ:ℂ) * 1) / ((σ:ℂ) - 1) ^ 2) (σ:ℂ) :=
    hd.hasDerivAt.div ((hasDerivAt_id _).sub_const 1) hne
  rw [hev.deriv_eq, hder.deriv, hev.eq_of_nhds]
  field_simp
  ring

theorem zetaHyp1_proof : ∃ C1 : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re ≤ 1 / (σ - 1) + C1 := by
  have hK : IsCompact (Complex.ofReal '' Set.Icc (1:ℝ) 2) := isCompact_Icc.image Complex.continuous_ofReal
  have hsub : Complex.ofReal '' Set.Icc (1:ℝ) 2 ⊆ {s : ℂ | 0 < s.re} := by
    rintro _ ⟨x, hx, rfl⟩; simp; linarith [hx.1]
  have hc : ContinuousOn (fun s => deriv zH s / zH s) (Complex.ofReal '' Set.Icc (1:ℝ) 2) := by
    refine ContinuousOn.div (zH_deriv_cont.mono hsub) ((zH_diffOn.continuousOn).mono hsub) ?_
    rintro _ ⟨x, hx, rfl⟩; exact zH_ne_zero_real hx.1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨M, fun σ h1 h2 => ?_⟩
  rw [neg_logderiv_eq h1]
  have hb := hM (σ:ℂ) ⟨σ, ⟨h1.le, h2⟩, rfl⟩
  have hre : (deriv zH (σ:ℂ) / zH (σ:ℂ)).re ≥ -M := by
    have := Complex.abs_re_le_norm (deriv zH (σ:ℂ) / zH (σ:ℂ))
    have := neg_abs_le (deriv zH (σ:ℂ) / zH (σ:ℂ)).re
    linarith
  have hr : (1 / ((σ:ℂ) - 1)).re = 1 / (σ - 1) := by
    have : (1 / ((σ:ℂ) - 1)) = ((1 / (σ - 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [Complex.sub_re, hr]; linarith


open Real

theorem L1_trig' (θ : ℝ) : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  rw [Real.cos_two_mul]
  nlinarith [sq_nonneg (1 + Real.cos θ)]

lemma lam_term_re (σ t : ℝ) (n : ℕ) :
    (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ:ℂ) + t * Complex.I) n).re
      = ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n:ℝ) ≠ 0 := by positivity
    have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_def_of_ne_zero hnc, div_eq_mul_inv,
      ← Complex.exp_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
    rw [Complex.re_ofReal_mul, Complex.exp_re, Real.rpow_def_of_pos (by positivity)]
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [Real.cos_neg]
    ring_nf


lemma neg_logderiv_re (σ t : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n)) ∧
    (-deriv riemannZeta ((σ:ℂ) + t * Complex.I) / riemannZeta ((σ:ℂ) + t * Complex.I)).re
      = ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  have hre : 1 < ((σ:ℂ) + t * Complex.I).re := by simpa using hσ
  have hs := ArithmeticFunction.LSeriesSummable_vonMangoldt hre
  have hsum : Summable (fun n : ℕ => (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ:ℂ) + t * Complex.I) n).re) :=
    hs.mapL Complex.reCLM
  simp_rw [lam_term_re] at hsum
  refine ⟨hsum, ?_⟩
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, LSeries,
    Complex.re_tsum hs]
  exact tsum_congr (fun n => lam_term_re σ t n)

theorem logderiv_341 {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re
      + 4 * (-deriv riemannZeta ((σ:ℂ) + t * Complex.I) / riemannZeta ((σ:ℂ) + t * Complex.I)).re
      + (-deriv riemannZeta ((σ:ℂ) + (2*t:ℝ) * Complex.I) / riemannZeta ((σ:ℂ) + (2*t:ℝ) * Complex.I)).re := by
  have h0 := neg_logderiv_re σ 0 hσ
  have h1 := neg_logderiv_re σ t hσ
  have h2 := neg_logderiv_re σ (2*t) hσ
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_mul, Real.cos_zero, mul_one] at h0
  rw [h0.2, h1.2, h2.2, ← tsum_mul_left, ← tsum_mul_left,
    ← (h0.1.mul_left 3).tsum_add (h1.1.mul_left 4),
    ← ((h0.1.mul_left 3).add (h1.1.mul_left 4)).tsum_add h2.1]
  refine tsum_nonneg (fun n => ?_)
  have hc := L1_trig' (t * Real.log n)
  have hp : 0 ≤ ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have : 3 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ))
      + 4 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n))
      + ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n)
      = (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ)) * (3 + 4 * Real.cos (t * Real.log n) + Real.cos (2 * (t * Real.log n))) := by
    rw [show 2 * t * Real.log n = 2 * (t * Real.log n) by ring]; ring
  show 0 ≤ 3 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ))
      + 4 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n))
      + ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n)
  rw [this]; exact mul_nonneg hp hc


def ZetaHyp1 : Prop := ∃ C1 : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
  (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re ≤ 1 / (σ - 1) + C1

def ZetaHyp3 : Prop := ∃ C : ℝ, ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ β : ℝ, 1 < σ → σ ≤ 2 → β < σ →
  riemannZeta ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
  (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
    ≤ C * Real.log |γ| - 1 / (σ - β)

def ZetaHyp3b : Prop := ∃ C : ℝ, ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
  (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
    ≤ C * Real.log |γ|

theorem zeta_zero_free_of_hyp (H1 : ZetaHyp1) (H3 : ZetaHyp3) (H3b : ZetaHyp3b) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  obtain ⟨C1, h1⟩ := H1
  obtain ⟨C3, h3⟩ := H3
  obtain ⟨C4, h4⟩ := H3b
  set K : ℝ := 6 * |C1| + 4 * |C3| + 2 * |C4| + 1 with hK
  have hK1 : 1 ≤ K := by
    have := abs_nonneg C1; have := abs_nonneg C3; have := abs_nonneg C4; linarith
  have hKpos : 0 < K := by linarith
  refine ⟨1 / (14 * K), by positivity, ?_⟩
  intro β t ht hβ hz
  have hlog2 : (1:ℝ)/2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL2 : Real.log 2 ≤ Real.log |t| := Real.log_le_log (by norm_num) ht
  set L := Real.log |t| with hL
  have hLpos : 0 < L := by linarith
  by_cases hb1 : 1 ≤ β
  · exact riemannZeta_ne_zero_of_one_le_re (s := (β:ℂ) + (t:ℂ) * Complex.I) (by simpa using hb1) hz
  push Not at hb1
  set a : ℝ := 1 / (2 * K * L) with ha
  have hapos : 0 < a := by positivity
  have hKL : 0 < K * L := by positivity
  have hσ1 : 1 < 1 + a := by linarith
  have hale : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]; nlinarith
  set σ : ℝ := 1 + a with hσ
  have hσ2 : σ ≤ 2 := by linarith
  have hβσ : β < σ := by linarith
  have e3 := logderiv_341 (σ := σ) (by linarith) t
  have hA := h1 σ (by linarith) hσ2
  have hB := h3 t ht σ β (by linarith) hσ2 hβσ hz
  have ht2 : 2 ≤ |2 * t| := by rw [abs_mul]; norm_num; linarith
  have hD := h4 (2*t) ht2 σ (by linarith) hσ2
  have hlog2t : Real.log |2 * t| ≤ 2 * L := by
    rw [abs_mul, Real.log_mul (by norm_num) (by positivity)]
    have : |(2:ℝ)| = 2 := by norm_num
    rw [this]; linarith
  have hsub : σ - 1 = a := by rw [hσ]; ring
  have hinv : 1 / (σ - 1) = 2 * K * L := by rw [hsub, ha]; field_simp
  rw [hinv] at hA
  have hd : 0 < σ - β := by linarith
  have hC1 : C1 ≤ 2 * |C1| * L := by
    have := le_abs_self C1; have := abs_nonneg C1; nlinarith
  have hC3 : C3 * L ≤ |C3| * L := mul_le_mul_of_nonneg_right (le_abs_self C3) hLpos.le
  have hC4 : C4 * Real.log |2 * t| ≤ |C4| * (2 * L) := by
    calc C4 * Real.log |2 * t| ≤ |C4| * Real.log |2 * t| :=
          mul_le_mul_of_nonneg_right (le_abs_self C4) (by linarith [Real.log_nonneg (show (1:ℝ) ≤ |2*t| by linarith)])
      _ ≤ |C4| * (2 * L) := mul_le_mul_of_nonneg_left hlog2t (abs_nonneg _)
  have hKe : K * L = 6 * |C1| * L + 4 * |C3| * L + 2 * |C4| * L + L := by rw [hK]; ring
  have hq : 4 * (1 / (σ - β)) ≤ 7 * K * L := by nlinarith
  have hqd : 4 ≤ 7 * K * L * (σ - β) := by
    have h1' : (1 / (σ - β)) * (σ - β) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hq hd.le]
  have hx : 1 / (14 * K) / L = 1 / (14 * K * L) := by field_simp
  rw [hx] at hβ
  have hlt : σ - β < 4 / (7 * K * L) := by
    have : 4 / (7 * K * L) = 1 / (2 * K * L) + 1 / (14 * K * L) := by field_simp; norm_num
    rw [this]; linarith
  rw [lt_div_iff₀ (by positivity)] at hlt
  nlinarith


theorem zeta_zero_free_region_of_hyp3 (H3 : ZetaHyp3) (H3b : ZetaHyp3b) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 :=
  zeta_zero_free_of_hyp zetaHyp1_proof H3 H3b

namespace QL

open ZetaAsymptotics

/-- ζ(σ) is the real series Σ 1/(n+1)^σ for real σ > 1. -/
theorem zeta_ofReal_eq_tsum {σ : ℝ} (hσ : 1 < σ) :
    riemannZeta (σ : ℂ) = ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hσ)]
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ σ) :=
    Real.summable_one_div_nat_rpow.mpr hσ
  have h1 : (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ) = ∑' n : ℕ, 1 / (n : ℝ) ^ σ := by
    rw [hs.tsum_eq_zero_add]
    simp [Real.zero_rpow (by linarith : σ ≠ 0)]
  rw [h1, Complex.ofReal_tsum]
  congr 1
  funext n
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  simp

theorem zeta_real_im_zero {σ : ℝ} (hσ : 1 < σ) : (riemannZeta (σ : ℂ)).im = 0 := by
  rw [zeta_ofReal_eq_tsum hσ, Complex.ofReal_im]

lemma term_le_tele {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) :
    term n σ ≤ ((n : ℝ) ^ (-σ) - ((n : ℝ) + 1) ^ (-σ)) / σ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) ∉ Set.uIcc (n : ℝ) (n + 1) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro h; linarith [h.1]
  have hI : ∫ x in (n : ℝ)..(n + 1), x ^ (-σ - 1)
      = ((n : ℝ) ^ (-σ) - ((n : ℝ) + 1) ^ (-σ)) / σ := by
    rw [integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
    have : -σ - 1 + 1 = -σ := by ring
    rw [this]
    field_simp
    ring
  rw [← hI]
  unfold term
  apply intervalIntegral.integral_mono_on (by linarith) (term_welldef hn hσ)
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.rpow_const continuousOn_id
    intro x hx; left
    rw [Set.uIcc_of_le (by linarith)] at hx
    simp only [id]; linarith [hx.1]
  · intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hpos : 0 < x ^ (σ + 1) := Real.rpow_pos_of_pos hx0 _
    rw [show -σ - 1 = -(σ + 1) by ring, Real.rpow_neg hx0.le, div_le_iff₀ hpos,
      inv_mul_cancel₀ hpos.ne']
    linarith [hx.2]

lemma termTSum_le {σ : ℝ} (hσ : 1 < σ) : termTSum σ ≤ 1 / σ := by
  have hσ0 : 0 < σ := by linarith
  unfold termTSum
  apply Real.tsum_le_of_sum_range_le (fun n => term_nonneg _ _)
  intro N
  calc ∑ i ∈ Finset.range N, term (i + 1) σ
      ≤ ∑ i ∈ Finset.range N,
          (((i + 1 : ℕ) : ℝ) ^ (-σ) - (((i + 1 : ℕ) : ℝ) + 1) ^ (-σ)) / σ :=
        Finset.sum_le_sum (fun i _ => term_le_tele (Nat.succ_pos i) hσ0)
    _ = (((0 + 1 : ℕ) : ℝ) ^ (-σ) - (((N + 1 : ℕ) : ℝ)) ^ (-σ)) / σ := by
        rw [← Finset.sum_div]
        congr 1
        have := Finset.sum_range_sub' (fun i : ℕ => (((i + 1 : ℕ) : ℝ)) ^ (-σ)) N
        rw [← this]
        apply Finset.sum_congr rfl
        intro i _
        push_cast; ring_nf
    _ ≤ 1 / σ := by
        apply div_le_div_of_nonneg_right _ hσ0.le
        have : 0 ≤ (((N + 1 : ℕ) : ℝ)) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        simp only [zero_add, Nat.cast_one, Real.one_rpow]
        linarith

theorem zeta_real_bounds {σ : ℝ} (hσ : 1 < σ) :
    1 / (σ - 1) ≤ (riemannZeta (σ : ℂ)).re ∧ (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  rw [zeta_ofReal_eq_tsum hσ, Complex.ofReal_re]
  have hA := zeta_limit_aux1 hσ
  have hT0 : 0 ≤ termTSum σ := tsum_nonneg (fun n => term_nonneg _ _)
  have hT1 := termTSum_le hσ
  have hT1' : σ * termTSum σ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hT1 hσ0.le
    rwa [mul_one_div_cancel hσ0.ne'] at this
  have hsplit : σ / (σ - 1) = 1 / (σ - 1) + 1 := by field_simp; ring
  constructor
  · nlinarith
  · rw [hsplit]; nlinarith


theorem zeta_345_ge_one {x : ℝ} (hx : 0 < x) (y : ℝ) :
    1 ≤ ‖riemannZeta (1 + (x:ℂ))‖ ^ 3 * ‖riemannZeta (1 + (x:ℂ) + Complex.I * y)‖ ^ 4 *
        ‖riemannZeta (1 + (x:ℂ) + 2 * Complex.I * y)‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one (1 : DirichletCharacter ℂ 1) hx y
  have e1 : DirichletCharacter.LFunctionTrivChar 1 = riemannZeta := by
    funext s
    simp [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  have e2 : ((1 : DirichletCharacter ℂ 1) ^ 2) = 1 := by simp
  rw [e2, e1, DirichletCharacter.LFunction_modOne_eq] at h
  simpa [norm_mul, norm_pow, mul_assoc] using h

theorem zeta_345_sigma {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖riemannZeta (σ:ℂ)‖ ^ 3 * ‖riemannZeta ((σ:ℂ) + Complex.I * t)‖ ^ 4 *
        ‖riemannZeta ((σ:ℂ) + 2 * Complex.I * t)‖ := by
  have h := zeta_345_ge_one (x := σ - 1) (by linarith) t
  have e : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) = (σ:ℂ) := by push_cast; ring
  rwa [e] at h


theorem zeta_quant_lower {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ((σ - 1) / σ) ^ 3 ≤ ‖riemannZeta ((σ:ℂ) + Complex.I * t)‖ ^ 4 *
      ‖riemannZeta ((σ:ℂ) + 2 * Complex.I * t)‖ := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  obtain ⟨hl, hu⟩ := zeta_real_bounds hσ
  have him := zeta_real_im_zero hσ
  have hpos : 0 < (riemannZeta (σ:ℂ)).re := lt_of_lt_of_le (by positivity) hl
  have hn : ‖riemannZeta (σ:ℂ)‖ = (riemannZeta (σ:ℂ)).re := by
    have : riemannZeta (σ:ℂ) = ((riemannZeta (σ:ℂ)).re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    simp
  have h := zeta_345_sigma hσ t
  rw [hn] at h
  set M := σ / (σ - 1) with hM
  set X := ‖riemannZeta ((σ:ℂ) + Complex.I * t)‖ ^ 4 * ‖riemannZeta ((σ:ℂ) + 2 * Complex.I * t)‖ with hX
  have hX0 : 0 ≤ X := by positivity
  have h3 : (riemannZeta (σ:ℂ)).re ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hpos.le hu 3
  have h1 : 1 ≤ M ^ 3 * X := by
    calc (1:ℝ) ≤ (riemannZeta (σ:ℂ)).re ^ 3 * ‖riemannZeta ((σ:ℂ) + Complex.I * t)‖ ^ 4 *
        ‖riemannZeta ((σ:ℂ) + 2 * Complex.I * t)‖ := h
      _ = (riemannZeta (σ:ℂ)).re ^ 3 * X := by rw [hX]; ring
      _ ≤ M ^ 3 * X := mul_le_mul_of_nonneg_right h3 hX0
  have hk : ((σ - 1) / σ) ^ 3 * M ^ 3 = 1 := by
    rw [hM]; field_simp
  have hp : 0 ≤ ((σ - 1) / σ) ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hp]

end QL
open Complex

/-- Zero-free Landau lemma (center 0): a nonvanishing analytic f on a disk with
  ‖f‖ ≤ e^M ‖f 0‖ has ‖f'/f‖ ≤ 8 (M+1) R/(R-r)^2 on the smaller disk. -/
theorem landau_zero_free_0 {f : ℂ → ℂ} {R r M : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hne : ∀ w ∈ Metric.ball (0:ℂ) R, f w ≠ 0)
    (hM : 0 ≤ M) (hb : ∀ w ∈ Metric.ball (0:ℂ) R, ‖f w‖ ≤ Real.exp M * ‖f 0‖)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖deriv f z / f z‖ ≤ 8 * (M + 1) * R / (R - r) ^ 2 := by
  set D := Metric.ball (0:ℂ) R with hD
  have hR : 0 < R := by linarith
  have h0D : (0:ℂ) ∈ D := Metric.mem_ball_self hR
  have hDo : IsOpen D := Metric.isOpen_ball
  have hd : DifferentiableOn ℂ (fun w => deriv f w / f w) D :=
    (hf.deriv hDo).div hf hne
  obtain ⟨g, hg⟩ := hd.isExactOn_ball
  set L : ℂ → ℂ := fun w => g w - g 0 with hL
  have hLd : ∀ w ∈ D, HasDerivAt L (deriv f w / f w) w := fun w hw => (hg w hw).sub_const _
  have hLdiff : DifferentiableOn ℂ L D := fun w hw => (hLd w hw).differentiableAt.differentiableWithinAt
  have hL0 : L 0 = 0 := by simp [hL]
  -- f = f 0 * exp L
  have hQ : ∀ w ∈ D, f w * Complex.exp (-L w) = f 0 * Complex.exp (-L 0) := by
    intro w hw
    have hfd : ∀ u ∈ D, HasDerivAt f (deriv f u) u := fun u hu =>
      (hf.differentiableAt (hDo.mem_nhds hu)).hasDerivAt
    have hQd : ∀ u ∈ D, HasDerivAt (fun u => f u * Complex.exp (-L u)) 0 u := by
      intro u hu
      have h1 := (hfd u hu).mul ((hLd u hu).neg.cexp)
      convert h1 using 1
      field_simp [hne u hu]
      ring
    refine hDo.is_const_of_deriv_eq_zero (convex_ball 0 R).isPreconnected
      (fun u hu => (hQd u hu).differentiableAt.differentiableWithinAt) (fun u hu => ?_) hw h0D
    exact (hQd u hu).deriv
  have hfe : ∀ w ∈ D, f w = f 0 * Complex.exp (L w) := by
    intro w hw
    have := hQ w hw
    rw [hL0, neg_zero, Complex.exp_zero, mul_one] at this
    rw [← this, mul_assoc, ← Complex.exp_add]; simp
  have hf0 : 0 < ‖f 0‖ := norm_pos_iff.mpr (hne 0 h0D)
  have hre : ∀ w ∈ D, (L w).re ≤ M + 1 := by
    intro w hw
    have h1 := hb w hw
    rw [hfe w hw, norm_mul, Complex.norm_exp, mul_comm] at h1
    have h2 : Real.exp (L w).re ≤ Real.exp M := le_of_mul_le_mul_right h1 hf0
    rw [Real.exp_le_exp] at h2; linarith
  have hBC : ∀ u ∈ D, ‖L u‖ ≤ 2 * (M + 1) * ‖u‖ / (R - ‖u‖) := by
    intro u hu
    have := borelCaratheodory (by linarith : 0 < M + 1) hLdiff hre hR hu
    rw [hL0, norm_zero, zero_mul, zero_div, add_zero] at this
    exact this
  set ρ := (R - r) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hzD : z ∈ D := by rw [hD, Metric.mem_ball, dist_zero_right]; linarith
  have hsub : Metric.closedBall z ρ ⊆ D := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    rw [hD, Metric.mem_ball, dist_zero_right]
    have := norm_le_insert' u z
    have : ‖u‖ ≤ ‖z‖ + ‖u - z‖ := by
      have := norm_add_le z (u - z); simpa using this
    rw [hρ] at hu; linarith
  have hdc : DiffContOnCl ℂ L (Metric.ball z ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hρ0.ne']
    exact hLdiff.mono hsub
  have hsph : ∀ u ∈ Metric.sphere z ρ, ‖L u‖ ≤ 4 * (M + 1) * R / (R - r) := by
    intro u hu
    have huD := hsub (Metric.sphere_subset_closedBall hu)
    rw [Metric.mem_sphere, dist_eq_norm] at hu
    have hun : ‖u‖ ≤ (R + r) / 2 := by
      have : ‖u‖ ≤ ‖z‖ + ‖u - z‖ := by
        have := norm_add_le z (u - z); simpa using this
      rw [hρ] at hu; linarith
    refine (hBC u huD).trans ?_
    have hden : (R - r) / 2 ≤ R - ‖u‖ := by linarith
    have hpos : 0 < (R - r) / 2 := by linarith
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hu0 : 0 ≤ ‖u‖ := norm_nonneg _
    have hM1 : 0 ≤ M + 1 := by linarith
    have hu1 : ‖u‖ ≤ R := by linarith
    have : 2 * (M + 1) * ‖u‖ * (R - r) ≤ 2 * (M + 1) * R * (R - r) := by
      have : 0 ≤ R - r := by linarith
      gcongr
    have : 2 * (M + 1) * R * (R - r) ≤ 4 * (M + 1) * R * (R - ‖u‖) := by
      have : 0 ≤ (M + 1) * R := by positivity
      nlinarith
    linarith
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ0 hdc hsph
  rw [(hLd z hzD).deriv] at hC
  refine hC.trans (le_of_eq ?_)
  rw [hρ]; field_simp; ring


noncomputable def zprod (zs : List ℂ) (w : ℂ) : ℂ := (zs.map (fun ρ => w - ρ)).prod

lemma zprod_cons (a : ℂ) (zs : List ℂ) (w : ℂ) : zprod (a :: zs) w = (w - a) * zprod zs w := by
  simp [zprod]

lemma zprod_ne (zs : List ℂ) (z : ℂ) (hne : ∀ ρ ∈ zs, z ≠ ρ) : zprod zs z ≠ 0 := by
  induction zs with
  | nil => simp [zprod]
  | cons a zs ih =>
    rw [zprod_cons]
    exact mul_ne_zero (sub_ne_zero.mpr (hne a (by simp))) (ih (fun ρ hρ => hne ρ (by simp [hρ])))

lemma zprod_norm_le (zs : List ℂ) (s0 w : ℂ) (c : ℝ) (h1 : ∀ ρ ∈ zs, ‖s0 - ρ‖ ≤ c)
    (h2 : ∀ ρ ∈ zs, c ≤ ‖w - ρ‖) : ‖zprod zs s0‖ ≤ ‖zprod zs w‖ := by
  induction zs with
  | nil => simp [zprod]
  | cons a zs ih =>
    rw [zprod_cons, zprod_cons, norm_mul, norm_mul]
    exact mul_le_mul ((h1 a (by simp)).trans (h2 a (by simp)))
      (ih (fun ρ hρ => h1 ρ (by simp [hρ])) (fun ρ hρ => h2 ρ (by simp [hρ])))
      (norm_nonneg _) (norm_nonneg _)

lemma zprod_hasDeriv (zs : List ℂ) (h : ℂ → ℂ) (z : ℂ) (hd : HasDerivAt h (deriv h z) z)
    (hne : ∀ ρ ∈ zs, z ≠ ρ) (hz : h z ≠ 0) :
    HasDerivAt (fun w => zprod zs w * h w)
      (zprod zs z * h z * ((zs.map (fun ρ => 1 / (z - ρ))).sum + deriv h z / h z)) z := by
  induction zs with
  | nil =>
    convert hd using 1
    · funext w; simp [zprod]
    · simp [zprod]; field_simp
  | cons a zs ih =>
    have ha : z - a ≠ 0 := sub_ne_zero.mpr (hne a (by simp))
    have ih' := ih (fun ρ hρ => hne ρ (by simp [hρ]))
    have h1 := ((hasDerivAt_id z).sub_const a).mul ih'
    convert h1 using 1
    · funext w; simp [zprod_cons]; ring
    · simp only [zprod_cons, List.map_cons, List.sum_cons, id]
      field_simp
      ring

/-- Landau lemma for a factored function f = (∏ (w - ρ)) h, h zero-free on the inner disk. -/
theorem landau_factored {f h : ℂ → ℂ} {s0 : ℂ} {r1 r2 R M : ℝ} (hr1 : 0 ≤ r1) (h12 : r1 < r2)
    (h2R : 2 * r2 ≤ R) (zs : List ℂ) (hzs : ∀ ρ ∈ zs, ‖ρ - s0‖ ≤ r2)
    (hh : DifferentiableOn ℂ h (Metric.closedBall s0 R))
    (hhne : ∀ w ∈ Metric.closedBall s0 r2, h w ≠ 0)
    (hfac : ∀ w ∈ Metric.closedBall s0 R, f w = zprod zs w * h w)
    (hf0 : f s0 ≠ 0) (hM : 0 ≤ M)
    (hb : ∀ w ∈ Metric.closedBall s0 R, ‖f w‖ ≤ Real.exp M * ‖f s0‖)
    {z : ℂ} (hz : ‖z - s0‖ ≤ r1) (hzne : ∀ ρ ∈ zs, z ≠ ρ) :
    ‖deriv f z / f z - (zs.map (fun ρ => 1 / (z - ρ))).sum‖ ≤ 8 * (M + 1) * r2 / (r2 - r1) ^ 2 := by
  have hr2 : 0 < r2 := by linarith
  have hR : 0 < R := by linarith
  have hs0R : s0 ∈ Metric.closedBall s0 R := Metric.mem_closedBall_self hR.le
  have hs0r2 : s0 ∈ Metric.closedBall s0 r2 := Metric.mem_closedBall_self hr2.le
  have hP0 : zprod zs s0 ≠ 0 := by
    intro h0; apply hf0; rw [hfac s0 hs0R, h0, zero_mul]
  have hhs0 : h s0 ≠ 0 := hhne s0 hs0r2
  have hhd : ∀ w ∈ Metric.ball s0 R, DifferentiableAt ℂ h w := fun w hw =>
    hh.differentiableAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) Metric.ball_subset_closedBall)
  -- maximum modulus for h
  have hmax : ∀ w ∈ Metric.closedBall s0 R, ‖h w‖ ≤ Real.exp M * ‖h s0‖ := by
    intro w hw
    have hdc : DiffContOnCl ℂ h (Metric.ball s0 R) := by
      apply DifferentiableOn.diffContOnCl; rw [closure_ball s0 hR.ne']; exact hh
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc ?_
      (by rw [closure_ball s0 hR.ne']; exact hw)
    intro u hu
    rw [frontier_ball s0 hR.ne'] at hu
    have huR : u ∈ Metric.closedBall s0 R := Metric.sphere_subset_closedBall hu
    rw [Metric.mem_sphere, dist_eq_norm] at hu
    have hPle : ‖zprod zs s0‖ ≤ ‖zprod zs u‖ := by
      refine zprod_norm_le zs s0 u r2 (fun ρ hρ => by rw [norm_sub_rev]; exact hzs ρ hρ) (fun ρ hρ => ?_)
      have := norm_sub_norm_le (u - s0) (ρ - s0)
      have e : u - s0 - (ρ - s0) = u - ρ := by ring
      rw [e] at this; have := hzs ρ hρ; linarith
    have hfu := hb u huR
    rw [hfac u huR, hfac s0 hs0R, norm_mul, norm_mul] at hfu
    have hpos : 0 < ‖zprod zs s0‖ := norm_pos_iff.mpr hP0
    have : ‖zprod zs s0‖ * ‖h u‖ ≤ ‖zprod zs s0‖ * (Real.exp M * ‖h s0‖) := by
      calc ‖zprod zs s0‖ * ‖h u‖ ≤ ‖zprod zs u‖ * ‖h u‖ := by gcongr
        _ ≤ Real.exp M * (‖zprod zs s0‖ * ‖h s0‖) := hfu
        _ = ‖zprod zs s0‖ * (Real.exp M * ‖h s0‖) := by ring
    exact le_of_mul_le_mul_left this hpos
  -- zero-free lemma for φ u = h (s0 + u)
  set φ : ℂ → ℂ := fun u => h (s0 + u) with hφ
  have hball : ∀ u ∈ Metric.ball (0:ℂ) r2, s0 + u ∈ Metric.closedBall s0 r2 ∧ s0 + u ∈ Metric.ball s0 R := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]; simp; linarith
    · rw [Metric.mem_ball, dist_eq_norm]; simp; linarith
  have hφd : DifferentiableOn ℂ φ (Metric.ball 0 r2) := by
    intro u hu
    exact ((hhd _ (hball u hu).2).comp u ((differentiableAt_const s0).add differentiableAt_id)).differentiableWithinAt
  have hφne : ∀ u ∈ Metric.ball (0:ℂ) r2, φ u ≠ 0 := fun u hu => hhne _ (hball u hu).1
  have hφb : ∀ u ∈ Metric.ball (0:ℂ) r2, ‖φ u‖ ≤ Real.exp M * ‖φ 0‖ := by
    intro u hu
    have := hmax _ (Metric.closedBall_subset_closedBall (by linarith) (hball u hu).1)
    simpa [hφ] using this
  have hzz : ‖z - s0‖ ≤ r1 := hz
  have key := landau_zero_free_0 hr1 h12 hφd hφne hM hφb hzz
  have hdφ : deriv φ (z - s0) = deriv h z := by
    rw [hφ, deriv_comp_const_add]; congr 1; ring
  have hφz : φ (z - s0) = h z := by simp [hφ]
  rw [hdφ, hφz] at key
  -- log-derivative of f
  have hzR : z ∈ Metric.ball s0 R := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hzr2 : z ∈ Metric.closedBall s0 r2 := by rw [Metric.mem_closedBall, dist_eq_norm]; linarith
  have hhz : h z ≠ 0 := hhne z hzr2
  have hPz : zprod zs z ≠ 0 := zprod_ne zs z hzne
  have hev : f =ᶠ[nhds z] (fun w => zprod zs w * h w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzR] with w hw
    exact hfac w (Metric.ball_subset_closedBall hw)
  have hD := zprod_hasDeriv zs h z (hhd z hzR).hasDerivAt hzne hhz
  rw [hev.deriv_eq, hD.deriv, hfac z (Metric.ball_subset_closedBall hzR)]
  have : zprod zs z * h z * ((zs.map (fun ρ => 1 / (z - ρ))).sum + deriv h z / h z) / (zprod zs z * h z)
      - (zs.map (fun ρ => 1 / (z - ρ))).sum = deriv h z / h z := by
    field_simp; ring
  rw [this]; exact key


lemma zprod_norm_le_pow (zs : List ℂ) (s0 : ℂ) (c : ℝ) (hc : 0 ≤ c) (h1 : ∀ ρ ∈ zs, ‖s0 - ρ‖ ≤ c) :
    ‖zprod zs s0‖ ≤ c ^ zs.length := by
  induction zs with
  | nil => simp [zprod]
  | cons a zs ih =>
    rw [zprod_cons, norm_mul, List.length_cons, pow_succ, mul_comm (c ^ _)]
    exact mul_le_mul (h1 a (by simp)) (ih (fun ρ hρ => h1 ρ (by simp [hρ]))) (norm_nonneg _) hc

lemma zprod_norm_ge_pow (zs : List ℂ) (w : ℂ) (c : ℝ) (hc : 0 ≤ c) (h1 : ∀ ρ ∈ zs, c ≤ ‖w - ρ‖) :
    c ^ zs.length ≤ ‖zprod zs w‖ := by
  induction zs with
  | nil => simp [zprod]
  | cons a zs ih =>
    rw [zprod_cons, norm_mul, List.length_cons, pow_succ, mul_comm (c ^ _)]
    exact mul_le_mul (h1 a (by simp)) (ih (fun ρ hρ => h1 ρ (by simp [hρ]))) (pow_nonneg hc _)
      (norm_nonneg _)

/-- Finite Weierstrass division on a disk for an entire function: all zeros in the inner disk
  are divided out, with the number of steps bounded by the growth (a Jensen-type count). -/
theorem factor_exists {f : ℂ → ℂ} {s0 : ℂ} {r2 R M : ℝ} (hr2 : 0 < r2) (h2R : 2 * r2 < R)
    (hf : Differentiable ℂ f) (hf0 : f s0 ≠ 0)
    (hb : ∀ w ∈ Metric.closedBall s0 R, ‖f w‖ ≤ Real.exp M * ‖f s0‖) :
    ∃ zs : List ℂ, ∃ h : ℂ → ℂ, (∀ ρ ∈ zs, ‖ρ - s0‖ ≤ r2) ∧ Differentiable ℂ h ∧
      (∀ w ∈ Metric.closedBall s0 r2, h w ≠ 0) ∧ ∀ w, f w = zprod zs w * h w := by
  have hR : 0 < R := by linarith
  have step : ∀ n : ℕ, (∃ zs : List ℂ, ∃ h : ℂ → ℂ, zs.length = n ∧ (∀ ρ ∈ zs, ‖ρ - s0‖ ≤ r2) ∧
      Differentiable ℂ h ∧ ∀ w, f w = zprod zs w * h w) ∨
      (∃ zs : List ℂ, ∃ h : ℂ → ℂ, (∀ ρ ∈ zs, ‖ρ - s0‖ ≤ r2) ∧ Differentiable ℂ h ∧
      (∀ w ∈ Metric.closedBall s0 r2, h w ≠ 0) ∧ ∀ w, f w = zprod zs w * h w) := by
    intro n
    induction n with
    | zero => left; exact ⟨[], f, rfl, by simp, hf, by simp [zprod]⟩
    | succ n ih =>
      rcases ih with ⟨zs, h, hl, hz, hd, hfac⟩ | hg
      · by_cases hne : ∀ w ∈ Metric.closedBall s0 r2, h w ≠ 0
        · right; exact ⟨zs, h, hz, hd, hne, hfac⟩
        · push_neg at hne
          obtain ⟨ρ, hρ, hρ0⟩ := hne
          left
          refine ⟨ρ :: zs, dslope h ρ, by simp [hl], ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · rw [Metric.mem_closedBall, dist_eq_norm] at hρ; exact hρ
            · exact hz x hx
          · have := (Complex.differentiableOn_dslope (s := Set.univ) (c := ρ) (f := h)
              Filter.univ_mem).mpr hd.differentiableOn
            exact differentiableOn_univ.mp this
          · intro w
            rw [hfac w, zprod_cons]
            have := sub_smul_dslope h ρ w
            rw [hρ0, sub_zero, smul_eq_mul] at this
            rw [← this]; ring
      · right; exact hg
  set q : ℝ := (R - r2) / r2 with hq
  have hq1 : 1 < q := by rw [hq, lt_div_iff₀ hr2]; linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.exp M) hq1
  rcases step n with ⟨zs, h, hl, hz, hd, hfac⟩ | hg
  · exfalso
    have hs0R : s0 ∈ Metric.closedBall s0 R := Metric.mem_closedBall_self hR.le
    have hP0 : zprod zs s0 ≠ 0 := by intro h0; apply hf0; rw [hfac s0, h0, zero_mul]
    have hf0p : 0 < ‖f s0‖ := norm_pos_iff.mpr hf0
    have hA : ‖zprod zs s0‖ ≤ r2 ^ n := by
      rw [← hl]; exact zprod_norm_le_pow zs s0 r2 hr2.le (fun ρ hρ => by rw [norm_sub_rev]; exact hz ρ hρ)
    have hRr : 0 < R - r2 := by linarith
    have hmax : ‖h s0‖ ≤ Real.exp M * ‖f s0‖ / (R - r2) ^ n := by
      have hdc : DiffContOnCl ℂ h (Metric.ball s0 R) := hd.diffContOnCl
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc ?_
        (by rw [closure_ball s0 hR.ne']; exact hs0R)
      intro u hu
      rw [frontier_ball s0 hR.ne'] at hu
      have huR : u ∈ Metric.closedBall s0 R := Metric.sphere_subset_closedBall hu
      rw [Metric.mem_sphere, dist_eq_norm] at hu
      have hPu : (R - r2) ^ n ≤ ‖zprod zs u‖ := by
        rw [← hl]
        refine zprod_norm_ge_pow zs u (R - r2) hRr.le (fun ρ hρ => ?_)
        have := norm_sub_norm_le (u - s0) (ρ - s0)
        have e : u - s0 - (ρ - s0) = u - ρ := by ring
        rw [e] at this; have := hz ρ hρ; linarith
      have hfu := hb u huR
      rw [hfac u, norm_mul] at hfu
      rw [le_div_iff₀ (pow_pos hRr n)]
      calc ‖h u‖ * (R - r2) ^ n ≤ ‖h u‖ * ‖zprod zs u‖ := by gcongr
        _ = ‖zprod zs u‖ * ‖h u‖ := by ring
        _ ≤ _ := hfu
    have hfs : ‖f s0‖ ≤ r2 ^ n * (Real.exp M * ‖f s0‖ / (R - r2) ^ n) := by
      calc ‖f s0‖ = ‖zprod zs s0‖ * ‖h s0‖ := by rw [hfac s0, norm_mul]
        _ ≤ _ := mul_le_mul hA hmax (norm_nonneg _) (pow_nonneg hr2.le _)
    have hRq : R - r2 = q * r2 := by rw [hq]; field_simp
    rw [hRq, mul_pow] at hfs
    have hr2n : 0 < r2 ^ n := pow_pos hr2 n
    have hqn : 0 < q ^ n := pow_pos (by linarith) n
    have : r2 ^ n * (Real.exp M * ‖f s0‖ / (q ^ n * r2 ^ n)) = Real.exp M * ‖f s0‖ / q ^ n := by
      field_simp
    rw [this, le_div_iff₀ hqn] at hfs
    nlinarith
  · exact hg


lemma zprod_zero_mem (zs : List ℂ) (w : ℂ) (h : zprod zs w = 0) : w ∈ zs := by
  by_contra hc
  exact zprod_ne zs w (fun ρ hρ hwρ => hc (hwρ ▸ hρ)) h

lemma zprod_mem_zero (zs : List ℂ) (w : ℂ) (h : w ∈ zs) : zprod zs w = 0 := by
  by_contra hc
  induction zs with
  | nil => simp at h
  | cons a zs ih =>
    rw [zprod_cons] at hc
    rcases List.mem_cons.mp h with rfl | h'
    · simp at hc
    · exact ih h' (fun h0 => hc (by rw [h0, mul_zero]))

lemma inv_term_re_nonneg {z ρ : ℂ} (h : ρ.re < z.re) : 0 ≤ (1 / (z - ρ)).re := by
  rw [one_div, Complex.inv_re]
  exact div_nonneg (by simp; linarith) (Complex.normSq_nonneg _)

lemma re_sum_ge (zs : List ℂ) (z : ℂ) (hpos : ∀ ρ ∈ zs, ρ.re < z.re) :
    0 ≤ ((zs.map (fun ρ => 1 / (z - ρ))).sum).re ∧
    ∀ ρ0 ∈ zs, (1 / (z - ρ0)).re ≤ ((zs.map (fun ρ => 1 / (z - ρ))).sum).re := by
  induction zs with
  | nil => simp
  | cons a zs ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun ρ hρ => hpos ρ (by simp [hρ]))
    have ha := inv_term_re_nonneg (hpos a (by simp))
    simp only [List.map_cons, List.sum_cons, Complex.add_re]
    refine ⟨by linarith, fun ρ0 hρ0 => ?_⟩
    rcases List.mem_cons.mp hρ0 with rfl | h'
    · linarith
    · have := ih2 ρ0 h'; linarith

/-- UNCONDITIONAL Landau lemma for entire functions (Titchmarsh 3.9 Lemma α, Re form). -/
theorem landau_entire {f : ℂ → ℂ} {s0 z : ℂ} {r1 r2 R M : ℝ} (hr1 : 0 ≤ r1) (h12 : r1 < r2)
    (h2R : 2 * r2 < R) (hf : Differentiable ℂ f) (hf0 : f s0 ≠ 0) (hM : 0 ≤ M)
    (hb : ∀ w ∈ Metric.closedBall s0 R, ‖f w‖ ≤ Real.exp M * ‖f s0‖)
    (hz : ‖z - s0‖ ≤ r1) (hzeros : ∀ w ∈ Metric.closedBall s0 r2, f w = 0 → w.re < z.re) :
    (-deriv f z / f z).re ≤ 8 * (M + 1) * r2 / (r2 - r1) ^ 2 ∧
    ∀ ρ ∈ Metric.closedBall s0 r2, f ρ = 0 →
      (-deriv f z / f z).re ≤ 8 * (M + 1) * r2 / (r2 - r1) ^ 2 - (1 / (z - ρ)).re := by
  have hr2 : 0 < r2 := by linarith
  obtain ⟨zs, h, hzs, hd, hne, hfac⟩ := factor_exists hr2 h2R hf hf0 hb
  have hzsz : ∀ ρ ∈ zs, ρ.re < z.re := by
    intro ρ hρ
    refine hzeros ρ (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hzs ρ hρ) ?_
    rw [hfac ρ, zprod_mem_zero zs ρ hρ, zero_mul]
  have hzne : ∀ ρ ∈ zs, z ≠ ρ := fun ρ hρ hzρ => by have := hzsz ρ hρ; rw [hzρ] at this; linarith
  have key := landau_factored hr1 h12 h2R.le zs hzs hd.differentiableOn hne (fun w _ => hfac w) hf0 hM hb hz hzne
  set S := (zs.map (fun ρ => 1 / (z - ρ))).sum with hS
  set E := deriv f z / f z - S with hE
  have hre : (-deriv f z / f z).re = -S.re - E.re := by
    have : -deriv f z / f z = -S - E := by rw [hE, neg_div]; ring
    rw [this]; simp
  have hEre : -E.re ≤ 8 * (M + 1) * r2 / (r2 - r1) ^ 2 := by
    have := Complex.abs_re_le_norm E
    have := neg_abs_le E.re
    linarith
  obtain ⟨hS0, hS1⟩ := re_sum_ge zs z hzsz
  refine ⟨by rw [hre]; linarith, fun ρ hρ hρ0 => ?_⟩
  have hmem : ρ ∈ zs := by
    apply zprod_zero_mem
    rw [hfac ρ] at hρ0
    rcases mul_eq_zero.mp hρ0 with h1 | h1
    · exact h1
    · exact absurd h1 (hne ρ hρ)
  have := hS1 ρ hmem
  rw [hre]; linarith


lemma zeta_three_halves_lower (γ : ℝ) (hγ : 2 ≤ |γ|) :
    1 / (81 * |γ|) ≤ ‖riemannZeta ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖ := by
  have hq := QL.zeta_quant_lower (σ := 3/2) (by norm_num) γ
  have e1 : (((3/2:ℝ)):ℂ) + Complex.I * γ = (3/2:ℂ) + (γ:ℂ) * Complex.I := by push_cast; ring
  have e2 : (((3/2:ℝ)):ℂ) + 2 * Complex.I * γ = (((3/2:ℝ)):ℂ) + (((2*γ:ℝ)):ℂ) * Complex.I := by
    push_cast; ring
  rw [e1, e2] at hq
  have hγ0 : 0 < |γ| := by linarith
  -- upper bound for ζ(3/2 + 2iγ)
  set s2 : ℂ := (((3/2:ℝ)):ℂ) + (((2*γ:ℝ)):ℂ) * Complex.I with hs2
  have hs2re : s2.re = 3/2 := by simp [hs2]
  have hs2im : s2.im = 2 * γ := by simp [hs2]
  have hs21 : s2 ≠ 1 := by intro h; have := congrArg Complex.re h; rw [hs2re] at this; norm_num at this
  have hg := zeta_growth_raw s2 (by rw [hs2re]; norm_num) hs21
  have hn1 : 2 * |γ| ≤ ‖s2 - 1‖ := by
    have := Complex.abs_im_le_norm (s2 - 1)
    rw [Complex.sub_im, hs2im, Complex.one_im, sub_zero, abs_mul] at this; norm_num at this; linarith
  have hn2 : ‖s2‖ ≤ 3/2 + 2 * |γ| := by
    rw [hs2]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul]; norm_num
  have hz2 : ‖riemannZeta s2‖ ≤ 3 * |γ| := by
    have a : 1 / ‖s2 - 1‖ ≤ 1/4 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [hs2re] at hg
    have b : ‖s2‖ / (3/2) ≤ (3/2 + 2 * |γ|) / (3/2) := by gcongr
    linarith
  set x := ‖riemannZeta ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖ with hx
  have hx0 : 0 ≤ x := norm_nonneg _
  have h4 : 1 / 27 ≤ x ^ 4 * (3 * |γ|) := by
    have : ((3/2 - 1) / (3/2) : ℝ) ^ 3 = 1/27 := by norm_num
    rw [this] at hq
    exact hq.trans (mul_le_mul_of_nonneg_left hz2 (by positivity))
  by_contra hc
  push_neg at hc
  have ha : 1 / (81 * |γ|) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hx1 : x ≤ 1 := by linarith
  have hx4 : x ^ 4 ≤ x := by
    have : x ^ 4 = x * x ^ 3 := by ring
    rw [this]; exact mul_le_of_le_one_right hx0 (pow_le_one₀ hx0 hx1)
  have : x ^ 4 * (3 * |γ|) < 1 / 27 := by
    calc x ^ 4 * (3 * |γ|) ≤ x * (3 * |γ|) := by gcongr
      _ < 1 / (81 * |γ|) * (3 * |γ|) := by gcongr
      _ = 1 / 27 := by field_simp; ring
  linarith

lemma gz_disk_bound2 (γ : ℝ) (hγ : 2 ≤ |γ|) :
    ∀ w ∈ Metric.closedBall ((3/2:ℂ) + (γ:ℂ) * Complex.I) (6/5),
      ‖gz w‖ ≤ Real.exp (Real.log (3200 * |γ| ^ 2)) * ‖gz ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖ := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  set s0 : ℂ := (3/2:ℂ) + (γ:ℂ) * Complex.I with hs0
  have hγ0 : 0 < |γ| := by linarith
  rw [Real.exp_log (by positivity)]
  have hre := Complex.abs_re_le_norm (w - s0)
  have him := Complex.abs_im_le_norm (w - s0)
  have hre' : (w - s0).re = w.re - 3/2 := by simp [hs0]
  have him' : (w - s0).im = w.im - γ := by simp [hs0]
  rw [hre'] at hre; rw [him'] at him
  have hwre1 : 3/10 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
  have hwim : 4/5 ≤ |w.im| := by
    have h1 : |γ| ≤ |w.im| + |w.im - γ| := by
      have := abs_sub_abs_le_abs_sub γ w.im
      rw [abs_sub_comm γ w.im] at this; linarith
    linarith
  have hw1 : w ≠ 1 := by
    intro h; rw [h] at hwim; simp at hwim; linarith
  have hnw : ‖w‖ ≤ |γ| + 3 := by
    have h1 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
      have := norm_add_le s0 (w - s0); simpa using this
    have h2 : ‖s0‖ ≤ 3/2 + |γ| := by
      rw [hs0]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num
    linarith
  have hwm1 : 4/5 ≤ ‖w - 1‖ := by
    have := Complex.abs_im_le_norm (w - 1); simp at this; linarith
  have hwm1' : ‖w - 1‖ ≤ 3 * |γ| := by
    have := norm_sub_le w 1; rw [norm_one] at this; linarith
  have hz := zeta_growth_raw w (by linarith) hw1
  have hz2 : ‖riemannZeta w‖ ≤ 13 * |γ| := by
    have a : 1 / ‖w - 1‖ ≤ 5/4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have b : ‖w‖ / w.re ≤ 10/3 * (|γ| + 3) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ ‖w‖ := norm_nonneg _
      nlinarith
    linarith
  have hg : ‖gz w‖ ≤ 3 * |γ| * (13 * |γ|) := by
    rw [gz_of_ne hw1, norm_mul]
    exact mul_le_mul hwm1' hz2 (norm_nonneg _) (by linarith)
  have hs01 : s0 ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs0] at this; norm_num at this
  have hn1 : |γ| ≤ ‖s0 - 1‖ := by
    have := Complex.abs_im_le_norm (s0 - 1); simpa [hs0] using this
  have hgs0 : |γ| * (1 / (81 * |γ|)) ≤ ‖gz s0‖ := by
    rw [gz_of_ne hs01, norm_mul]
    exact mul_le_mul hn1 (zeta_three_halves_lower γ hγ) (by positivity) (norm_nonneg _)
  have hgs0' : 1 / 81 ≤ ‖gz s0‖ := by
    have : |γ| * (1 / (81 * |γ|)) = 1 / 81 := by field_simp
    linarith
  calc ‖gz w‖ ≤ 3 * |γ| * (13 * |γ|) := hg
    _ ≤ 3200 * |γ| ^ 2 * (1 / 81) := by nlinarith
    _ ≤ 3200 * |γ| ^ 2 * ‖gz s0‖ := by gcongr


lemma log_bounds2 (γ : ℝ) (hγ : 2 ≤ |γ|) :
    1/2 ≤ Real.log |γ| ∧ 0 ≤ Real.log (3200 * |γ| ^ 2) ∧
      Real.log (3200 * |γ| ^ 2) + 1 ≤ 22 * Real.log |γ| := by
  have hl2 : 1/2 ≤ Real.log |γ| := by
    have := Real.log_le_log (by norm_num) hγ
    have := Real.log_two_gt_d9; linarith
  have hγ0 : 0 < |γ| := by linarith
  refine ⟨hl2, Real.log_nonneg (by nlinarith), ?_⟩
  have h3200 : Real.log 3200 < 9 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) (by linarith : (2.7:ℝ) ≤ Real.exp 1) 9]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; linarith

lemma zeta_landau_core : ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
      ≤ C * Real.log |γ| ∧
    ∀ β : ℝ, |3/2 - β| ≤ 11/20 → β < σ → riemannZeta ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
      (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ C * Real.log |γ| - 1 / (σ - β) := by
  refine ⟨1760 * 22 + 1, by norm_num, ?_⟩
  intro γ hγ σ hσ1 hσ2
  set s0 : ℂ := (3/2:ℂ) + (γ:ℂ) * Complex.I with hs0
  set z : ℂ := (σ:ℂ) + (γ:ℂ) * Complex.I with hz
  obtain ⟨hl2, hM0, hlM⟩ := log_bounds2 γ hγ
  have hγ0 : 0 < |γ| := by linarith
  have hs01 : s0 ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs0] at this; norm_num at this
  have hgs0 : gz s0 ≠ 0 := by
    rw [gz_of_ne hs01]
    refine mul_ne_zero (sub_ne_zero.mpr hs01) (riemannZeta_ne_zero_of_one_le_re ?_)
    simp [hs0]; norm_num
  have hzs : z - s0 = ((σ - 3/2 : ℝ) : ℂ) := by rw [hz, hs0]; push_cast; ring
  have hzd : ‖z - s0‖ ≤ 1/2 := by
    rw [hzs, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzre : z.re = σ := by simp [hz]
  have hzeros : ∀ w ∈ Metric.closedBall s0 (11/20), gz w = 0 → w.re < z.re := by
    intro w _ hw0
    obtain ⟨_, hzw⟩ := gz_zero hw0
    rw [hzre]
    by_contra hc
    exact riemannZeta_ne_zero_of_one_le_re (by linarith) hzw
  obtain ⟨hA, hB⟩ := landau_entire (r1 := 1/2) (r2 := 11/20) (R := 6/5) (by norm_num) (by norm_num)
    (by norm_num) gz_differentiable hgs0 hM0 (gz_disk_bound2 γ hγ) hzd hzeros
  have hconst : (8 * (Real.log (3200 * |γ| ^ 2) + 1) * (11/20) / (11/20 - 1/2) ^ 2 : ℝ)
      = 1760 * (Real.log (3200 * |γ| ^ 2) + 1) := by norm_num; ring
  rw [hconst] at hA hB
  have hz1 : z ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp [hz] at this; rw [this] at hγ; simp at hγ; linarith
  have hzz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hzre]; linarith)
  have hrel := gz_logderiv hz1 hzz
  have hlog : (-deriv riemannZeta z / riemannZeta z).re = (-deriv gz z / gz z).re + (1 / (z - 1)).re := by
    rw [hrel]; simp
  have hr1 : (1 / (z - 1)).re ≤ 1/2 := by
    have h1 : |γ| ≤ ‖z - 1‖ := by
      have := Complex.abs_im_le_norm (z - 1); simpa [hz] using this
    have h2 : (1 / (z - 1)).re ≤ ‖1 / (z - 1)‖ := Complex.re_le_norm _
    rw [norm_div, norm_one] at h2
    have h3 : 1 / ‖z - 1‖ ≤ 1/2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hKM : 1760 * (Real.log (3200 * |γ| ^ 2) + 1) ≤ 1760 * 22 * Real.log |γ| := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [hlog]; nlinarith
  · intro β hβ hβσ hβz
    set ρ : ℂ := (β:ℂ) + (γ:ℂ) * Complex.I with hρ
    have hρs : ρ - s0 = ((β - 3/2 : ℝ) : ℂ) := by rw [hρ, hs0]; push_cast; ring
    have hρm : ρ ∈ Metric.closedBall s0 (11/20) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hρs, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact hβ
    have hρ0 : gz ρ = 0 := by
      have hρ1 : ρ ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp [hρ] at this; rw [this] at hγ; simp at hγ; linarith
      rw [gz_of_ne hρ1, hβz, mul_zero]
    have hb := hB ρ hρm hρ0
    have hzr : z - ρ = ((σ - β : ℝ) : ℂ) := by rw [hz, hρ]; push_cast; ring
    have hre1 : (1 / (z - ρ)).re = 1 / (σ - β) := by
      rw [hzr, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre1] at hb
    rw [hlog]; nlinarith

theorem zetaHyp3b_proof : ZetaHyp3b := by
  obtain ⟨C, _, hC⟩ := zeta_landau_core
  exact ⟨C, fun γ hγ σ h1 h2 => (hC γ hγ σ h1 h2).1⟩

theorem zetaHyp3_proof : ZetaHyp3 := by
  obtain ⟨C, hC0, hC⟩ := zeta_landau_core
  refine ⟨C + 40, fun γ hγ σ β h1 h2 hβσ hβz => ?_⟩
  obtain ⟨hl2, _, _⟩ := log_bounds2 γ hγ
  obtain ⟨hA, hB⟩ := hC γ hγ σ h1 h2
  by_cases hβ : |3/2 - β| ≤ 11/20
  · have := hB β hβ hβσ hβz
    have : 0 ≤ 40 * Real.log |γ| := by linarith
    nlinarith
  · have hβ' : β < 19/20 := by
      by_contra hc; push_neg at hc
      exact hβ (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hpos : 0 < σ - β := by linarith
    have hinv : 1 / (σ - β) ≤ 20 := by
      rw [div_le_iff₀ hpos]; linarith
    nlinarith

/-- The classical de la Vallée-Poussin zero-free region, UNCONDITIONAL. -/
theorem zeta_zero_free_region :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 :=
  zeta_zero_free_region_of_hyp3 zetaHyp3_proof zetaHyp3b_proof


namespace KK
open Complex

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

theorem p32_tele (n : ℝ) (hn : 1 ≤ n) :
    (n + 1) ^ (-(3/2:ℝ)) ≤ 2 * (n ^ (-(1/2:ℝ)) - (n + 1) ^ (-(1/2:ℝ))) := by
  have hc : ContinuousOn (fun u : ℝ => u ^ (-(3/2:ℝ))) (Set.uIcc n (n+1)) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := by linarith [hu.1]
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show n ≤ n + 1 by linarith)
    (intervalIntegrable_const (c := (n + 1) ^ (-(3/2:ℝ)))) hc.intervalIntegrable
    (fun u hu => Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) hu.2 (by norm_num))
  rw [intervalIntegral.integral_const, integral_rpow (Or.inr ⟨by norm_num, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)] at hmono
  have e : -(3/2:ℝ) + 1 = -(1/2) := by norm_num
  rw [e] at hmono
  simp only [add_sub_cancel_left, smul_eq_mul, one_mul] at hmono
  linarith

theorem sum32 : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(3/2:ℝ))) ∧
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(3/2:ℝ)) ≤ 1 + 2 ^ (-(3/2:ℝ)) + 2 * 2 ^ (-(1/2:ℝ)) := by
  have hs : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(3/2:ℝ))) := by
    have h := (Real.summable_nat_rpow (p := -(3/2:ℝ))).2 (by norm_num)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  refine ⟨hs, ?_⟩
  have ht := tele_real 2 (by norm_num) (1/2) (by norm_num)
  have hsplit := hs.sum_add_tsum_nat_add 2
  have hb : ∀ k : ℕ, ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(3/2:ℝ)) ≤
      2 * (((2:ℕ):ℝ) + k) ^ (-(1/2:ℝ)) - 2 * (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-(1/2:ℝ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := p32_tele ((2:ℝ) + k) (by linarith)
    have e1 : (((k + 2 : ℕ) : ℝ)) + 1 = (2:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((2:ℕ):ℝ) + (k+1:ℕ)) = (2:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((2:ℕ):ℝ) + k) = (2:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3]
    linarith
  have hs2 : Summable (fun k : ℕ => ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(3/2:ℝ))) :=
    (summable_nat_add_iff 2).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 ((ht.1.mul_left 2).congr (fun k => by ring))
  have hR : ∑' k : ℕ, (2 * (((2:ℕ):ℝ) + k) ^ (-(1/2:ℝ)) - 2 * (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-(1/2:ℝ)))
      = 2 * 2 ^ (-(1/2:ℝ)) := by
    have : (fun k : ℕ => 2 * (((2:ℕ):ℝ) + k) ^ (-(1/2:ℝ)) - 2 * (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-(1/2:ℝ)))
        = fun k : ℕ => 2 * ((((2:ℕ):ℝ) + k) ^ (-(1/2:ℝ)) - (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-(1/2:ℝ))) := by
      funext k; ring
    rw [this, tsum_mul_left, ht.2]; push_cast; ring
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(3/2:ℝ)) = 1 := by simp
  have f1 : (((1:ℕ):ℝ) + 1) ^ (-(3/2:ℝ)) = 2 ^ (-(3/2:ℝ)) := by norm_num
  rw [f0, f1]
  linarith

theorem emTail_one_bound (s : ℂ) (h : 1/2 < s.re) (hs : s ≠ 1) :
    ‖emTail 1 s‖ ≤ ‖s‖ * ((1 + 2 ^ (-(3/2:ℝ)) + 2 * 2 ^ (-(1/2:ℝ))) / 2) := by
  have h0 : 0 < s.re := by linarith
  have hS := sum32
  have hb : ∀ k : ℕ, ‖emD (((1:ℕ):ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((k:ℝ) + 1) ^ (-(3/2:ℝ))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half (((1:ℕ):ℝ) + k) (by push_cast; linarith) s h0 hs).trans ?_
    have e : (((1:ℕ):ℝ) + k) = (k:ℝ) + 1 := by push_cast; ring
    rw [e]
    have : ((k:ℝ) + 1) ^ (-(s.re + 1)) ≤ ((k:ℝ) + 1) ^ (-(3/2:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hn := norm_nonneg s
    nlinarith
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable 1 le_rfl s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable 1 le_rfl s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn := norm_nonneg s
  have := hS.2
  nlinarith

theorem two_rpow_facts : 0 < (2:ℝ) ^ (-(1/2:ℝ)) ∧ ((2:ℝ) ^ (-(1/2:ℝ))) ^ 2 = 1/2 ∧
    (2:ℝ) ^ (-(3/2:ℝ)) = (2:ℝ) ^ (-(1/2:ℝ)) / 2 := by
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  · rw [show (-(3/2:ℝ)) = -(1/2) + -1 by norm_num, Real.rpow_add (by norm_num)]
    norm_num
    ring

/-- First certified zero-free rectangle of the core: 1/2 < σ < 1, |t| ≤ 1/2. -/
theorem core_zero_free_low (s : ℂ) (h1 : 1/2 < s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 1/2) :
    riemannZeta s ≠ 0 := by
  intro hz
  have h0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  have e := zeta_euler_maclaurin 1 le_rfl s h0 hs1
  rw [hz] at e
  have hb := emTail_one_bound s h1 hs1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1']
    field_simp
    ring
  rw [hT, norm_div] at hb
  obtain ⟨hr0, hr2, hr3⟩ := two_rpow_facts
  rw [hr3] at hb
  set r := (2:ℝ) ^ (-(1/2:ℝ))
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1'
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_le_iff₀ hn1] at hb
  have hK : 1 ≤ ‖s - 1‖ * ((1 + r / 2 + 2 * r) / 2) := by
    exact le_of_mul_le_mul_left (by nlinarith : ‖s‖ * 1 ≤ ‖s‖ * (‖s - 1‖ * ((1 + r / 2 + 2 * r) / 2))) hsn
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have him : s.im ^ 2 ≤ 1/4 := by
    have := abs_le.1 h4; nlinarith
  have hle : ‖s - 1‖ ≤ r := by
    have : ‖s - 1‖ ^ 2 ≤ r ^ 2 := by rw [hsq, hr2]; nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr0.le (by norm_num)).1 this
  have hr34 : r < 3/4 := by nlinarith
  nlinarith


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

theorem emTail_one_bound_gen (s : ℂ) (h0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail 1 s‖ ≤ ‖s‖ * ((1 + 1 / s.re) / 2) := by
  have hS := sumgen s.re h0
  have hb : ∀ k : ℕ, ‖emD (((1:ℕ):ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((k:ℝ) + 1) ^ (-(s.re+1))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half (((1:ℕ):ℝ) + k) (by push_cast; linarith) s h0 hs).trans ?_
    have e : (((1:ℕ):ℝ) + k) = (k:ℝ) + 1 := by push_cast; ring
    rw [e]
    apply le_of_eq; ring
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable 1 le_rfl s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable 1 le_rfl s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn := norm_nonneg s
  have := hS.2
  nlinarith

/-- Zero-free disc criterion: ζ(s) ≠ 0 when 0 < σ and ‖s - 1‖ (σ+1) < 2σ. -/
theorem zeta_ne_zero_of_disc (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ * (s.re + 1) < 2 * s.re) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_one_bound_gen s h0 h1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1']
    field_simp
    ring
  rw [hT, norm_div] at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1'
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_le_iff₀ hn1] at hb
  have hK : 1 ≤ ‖s - 1‖ * ((1 + 1 / s.re) / 2) := by
    exact le_of_mul_le_mul_left (by nlinarith : ‖s‖ * 1 ≤ ‖s‖ * (‖s - 1‖ * ((1 + 1 / s.re) / 2))) hsn
  have e2 : ‖s - 1‖ * ((1 + 1 / s.re) / 2) = ‖s - 1‖ * (s.re + 1) / (2 * s.re) := by
    field_simp
  rw [e2, le_div_iff₀ (by linarith)] at hK
  linarith

theorem disc_of_sq (s : ℂ) (h0 : 0 < s.re)
    (h : ((s.re - 1) ^ 2 + s.im ^ 2) * (s.re + 1) ^ 2 < (2 * s.re) ^ 2) :
    ‖s - 1‖ * (s.re + 1) < 2 * s.re := by
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hp : 0 ≤ ‖s - 1‖ * (s.re + 1) := mul_nonneg (norm_nonneg _) (by linarith)
  have : (‖s - 1‖ * (s.re + 1)) ^ 2 < (2 * s.re) ^ 2 := by rw [mul_pow, hsq]; exact h
  exact (pow_lt_pow_iff_left₀ hp (by linarith) (by norm_num)).1 this

/-- Carve: 3/4 ≤ σ < 1, |t| ≤ 4/5 is zero-free. -/
theorem core_zero_free_34 (s : ℂ) (h1 : 3/4 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 4/5) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc s (by linarith) hs1
  apply disc_of_sq s (by linarith)
  have ht : s.im ^ 2 ≤ 16/25 := by have := abs_le.1 h4; nlinarith
  have hA : 0 ≤ (s.re + 1) ^ 2 := sq_nonneg _
  have hB : ((s.re - 1) ^ 2 + s.im ^ 2) * (s.re + 1) ^ 2 ≤ ((s.re - 1) ^ 2 + 16/25) * (s.re + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hA
  have hC : ((s.re - 1) ^ 2 + 16/25) * (s.re + 1) ^ 2 < (2 * s.re) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le), mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le)) (sub_nonneg.2 h1)]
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

theorem emTail_one_bound_gen2 (s : ℂ) (h0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail 1 s‖ ≤ ‖s‖ * ((1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) / 2) := by
  have hS := sumgen s.re h0
  have hS2 := sumgen2 s.re h0
  have hb : ∀ k : ℕ, ‖emD (((1:ℕ):ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((k:ℝ) + 1) ^ (-(s.re+1))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half (((1:ℕ):ℝ) + k) (by push_cast; linarith) s h0 hs).trans ?_
    have e : (((1:ℕ):ℝ) + k) = (k:ℝ) + 1 := by push_cast; ring
    rw [e]
    apply le_of_eq; ring
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable 1 le_rfl s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable 1 le_rfl s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn := norm_nonneg s
  nlinarith

/-- Sharper disc criterion: ‖s - 1‖ (1 + 2^-(σ+1) + 2^-σ/σ) < 2 ⇒ ζ(s) ≠ 0. -/
theorem zeta_ne_zero_of_disc2 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) < 2) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_one_bound_gen2 s h0 h1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1']
    field_simp
    ring
  rw [hT, norm_div] at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1'
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_le_iff₀ hn1] at hb
  set K := 1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re
  have hK : 1 ≤ ‖s - 1‖ * (K / 2) := by
    exact le_of_mul_le_mul_left (by nlinarith : ‖s‖ * 1 ≤ ‖s‖ * (‖s - 1‖ * (K / 2))) hsn
  linarith

theorem two_rpow_34 : (2:ℝ) ^ (-(3/4:ℝ)) ≤ 3/5 := by
  have hp : 0 < (2:ℝ) ^ (-(3/4:ℝ)) := by positivity
  have h4 : ((2:ℝ) ^ (-(3/4:ℝ))) ^ 4 = 1/8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (4:ℕ) ≠ 0)
  rw [h4] at this; norm_num at this

theorem K_le_34 (σ : ℝ) (hσ : 3/4 ≤ σ) : 1 + (2:ℝ) ^ (-(σ+1)) + 2 ^ (-σ) / σ ≤ 21/10 := by
  have hx : (2:ℝ) ^ (-σ) ≤ 3/5 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_34
  have hx0 : 0 < (2:ℝ) ^ (-σ) := by positivity
  have e : (2:ℝ) ^ (-(σ+1)) = 2 ^ (-σ) / 2 := by
    rw [show -(σ+1) = -σ + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  rw [e]
  have : 2 ^ (-σ) / σ ≤ 4/5 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- Carve: 3/4 ≤ σ < 1, |t| ≤ 9/10 is zero-free. -/
theorem core_zero_free_34_910 (s : ℂ) (h1 : 3/4 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 9/10) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc2 s (by linarith) hs1
  have hK := K_le_34 s.re h1
  have hK0 : 0 < 1 + (2:ℝ) ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re := by
    have : 0 < (2:ℝ) ^ (-(s.re+1)) := by positivity
    have : 0 < (2:ℝ) ^ (-s.re) / s.re := by apply div_pos (by positivity) (by linarith)
    linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 81/100 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 20/21 := by
    have : ‖s - 1‖ ^ 2 < (20/21) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (21/10) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 20/21 * (21/10) := by nlinarith
    _ = 2 := by norm_num

/-- Carve: 9/10 ≤ σ < 1, |t| ≤ 1 is zero-free. -/
theorem core_zero_free_910_1 (s : ℂ) (h1 : 9/10 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 1) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc2 s (by linarith) hs1
  have hx : (2:ℝ) ^ (-s.re) ≤ 3/5 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_34
  have hx0 : 0 < (2:ℝ) ^ (-s.re) := by positivity
  have e : (2:ℝ) ^ (-(s.re+1)) = 2 ^ (-s.re) / 2 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have hd : 2 ^ (-s.re) / s.re ≤ 2/3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hK : 1 + (2:ℝ) ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re ≤ 59/30 := by rw [e]; linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 1 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 101/100 := by
    have : ‖s - 1‖ ^ 2 < (101/100) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (59/30) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 101/100 * (59/30) := by nlinarith
    _ < 2 := by norm_num


theorem two_rpow_35 : (2:ℝ) ^ (-(3/5:ℝ)) ≤ 33/50 := by
  have hp : 0 < (2:ℝ) ^ (-(3/5:ℝ)) := by positivity
  have h5 : ((2:ℝ) ^ (-(3/5:ℝ))) ^ 5 = 1/8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (5:ℕ) ≠ 0)
  rw [h5] at this; norm_num at this

/-- Carve: 3/5 ≤ σ < 1, |t| ≤ 7/10 is zero-free. -/
theorem core_zero_free_35_710 (s : ℂ) (h1 : 3/5 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 7/10) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc2 s (by linarith) hs1
  have hx : (2:ℝ) ^ (-s.re) ≤ 33/50 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_35
  have hx0 : 0 < (2:ℝ) ^ (-s.re) := by positivity
  have e : (2:ℝ) ^ (-(s.re+1)) = 2 ^ (-s.re) / 2 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have hd : 2 ^ (-s.re) / s.re ≤ 11/10 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hK : 1 + (2:ℝ) ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re ≤ 243/100 := by rw [e]; linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 49/100 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 81/100 := by
    have : ‖s - 1‖ ^ 2 < (81/100) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (243/100) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 81/100 * (243/100) := by nlinarith
    _ < 2 := by norm_num


theorem sumgen3 (σ : ℝ) (hσ : 0 < σ) :
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(σ+1)) ≤ 1 + 2 ^ (-(σ+1)) + 3 ^ (-(σ+1)) + 3 ^ (-σ) / σ := by
  have hs := (sumgen σ hσ).1
  have ht := tele_real 3 (by norm_num) σ hσ
  have hsplit := hs.sum_add_tsum_nat_add 3
  have hb : ∀ k : ℕ, ((((k + 3 : ℕ) : ℝ)) + 1) ^ (-(σ+1)) ≤
      1 / σ * ((((3:ℕ):ℝ) + k) ^ (-σ) - (((3:ℕ):ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele σ hσ ((3:ℝ) + k) (by linarith)
    have e1 : (((k + 3 : ℕ) : ℝ)) + 1 = (3:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((3:ℕ):ℝ) + (k+1:ℕ)) = (3:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((3:ℕ):ℝ) + k) = (3:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3, one_div_mul_eq_div]
    exact this
  have hs2 : Summable (fun k : ℕ => ((((k + 3 : ℕ) : ℝ)) + 1) ^ (-(σ+1))) :=
    (summable_nat_add_iff 3).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 (ht.1.mul_left (1 / σ))
  rw [tsum_mul_left, ht.2] at hle
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(σ+1)) = 1 := by simp
  have f1 : (((1:ℕ):ℝ) + 1) ^ (-(σ+1)) = 2 ^ (-(σ+1)) := by norm_num
  have f2 : (((2:ℕ):ℝ) + 1) ^ (-(σ+1)) = 3 ^ (-(σ+1)) := by norm_num
  rw [f0, f1, f2]
  have : 1 / σ * ((3:ℕ):ℝ) ^ (-σ) = 3 ^ (-σ) / σ := by push_cast; ring
  linarith

theorem emTail_one_bound_gen3 (s : ℂ) (h0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail 1 s‖ ≤ ‖s‖ * ((1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re) / 2) := by
  have hS := sumgen s.re h0
  have hS3 := sumgen3 s.re h0
  have hb : ∀ k : ℕ, ‖emD (((1:ℕ):ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((k:ℝ) + 1) ^ (-(s.re+1))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half (((1:ℕ):ℝ) + k) (by push_cast; linarith) s h0 hs).trans ?_
    have e : (((1:ℕ):ℝ) + k) = (k:ℝ) + 1 := by push_cast; ring
    rw [e]
    apply le_of_eq; ring
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable 1 le_rfl s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable 1 le_rfl s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn := norm_nonneg s
  nlinarith

theorem zeta_ne_zero_of_disc3 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re) < 2) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_one_bound_gen3 s h0 h1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1']
    field_simp
    ring
  rw [hT, norm_div] at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1'
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_le_iff₀ hn1] at hb
  set K := 1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re
  have hK : 1 ≤ ‖s - 1‖ * (K / 2) := by
    exact le_of_mul_le_mul_left (by nlinarith : ‖s‖ * 1 ≤ ‖s‖ * (‖s - 1‖ * (K / 2))) hsn
  linarith

theorem two_rpow_910 : (2:ℝ) ^ (-(9/10:ℝ)) ≤ 536/1000 := by
  have hp : 0 < (2:ℝ) ^ (-(9/10:ℝ)) := by positivity
  have h5 : ((2:ℝ) ^ (-(9/10:ℝ))) ^ 10 = 1/512 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (10:ℕ) ≠ 0)
  rw [h5] at this; norm_num at this

theorem three_rpow_910 : (3:ℝ) ^ (-(9/10:ℝ)) ≤ 373/1000 := by
  have hp : 0 < (3:ℝ) ^ (-(9/10:ℝ)) := by positivity
  have h5 : ((3:ℝ) ^ (-(9/10:ℝ))) ^ 10 = 1/19683 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (10:ℕ) ≠ 0)
  rw [h5] at this; norm_num at this

/-- Carve: 9/10 ≤ σ < 1, |t| ≤ 11/10 is zero-free. -/
theorem core_zero_free_910_1110 (s : ℂ) (h1 : 9/10 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 11/10) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc3 s (by linarith) hs1
  have hx : (2:ℝ) ^ (-s.re) ≤ 536/1000 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_910
  have hy : (3:ℝ) ^ (-s.re) ≤ 373/1000 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans three_rpow_910
  have hy0 : 0 < (3:ℝ) ^ (-s.re) := by positivity
  have e : (2:ℝ) ^ (-(s.re+1)) = 2 ^ (-s.re) / 2 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have e3 : (3:ℝ) ^ (-(s.re+1)) = 3 ^ (-s.re) / 3 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have hd : 3 ^ (-s.re) / s.re ≤ 415/1000 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hK : 1 + (2:ℝ) ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re ≤ 1808/1000 := by
    rw [e, e3]; linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 121/100 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 1105/1000 := by
    have : ‖s - 1‖ ^ 2 < (1105/1000) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (1808/1000) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 1105/1000 * (1808/1000) := by nlinarith
    _ < 2 := by norm_num

end KK

/-- Real-axis disk bound for gz around 3/2 (explicit M = log 40). -/
lemma gz_disk_bound_real :
    ∀ w ∈ Metric.closedBall (3/2:ℂ) (6/5),
      ‖gz w‖ ≤ Real.exp (Real.log 40) * ‖gz (3/2:ℂ)‖ := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  rw [Real.exp_log (by norm_num)]
  have hs01 : (3/2:ℂ) ≠ 1 := by norm_num
  have hg0 : 1 ≤ ‖gz (3/2:ℂ)‖ := by
    rw [gz_of_ne hs01, norm_mul]
    have hb := (QL.zeta_real_bounds (σ := 3/2) (by norm_num)).1
    have e : ((3/2:ℝ):ℂ) = (3/2:ℂ) := by push_cast; ring
    rw [e] at hb
    have h1 : (2:ℝ) ≤ ‖riemannZeta (3/2:ℂ)‖ :=
      le_trans (by norm_num at hb ⊢; linarith) (Complex.re_le_norm _)
    have h2 : ‖(3/2:ℂ) - 1‖ = 1/2 := by norm_num
    rw [h2]; linarith
  have hre := Complex.abs_re_le_norm (w - 3/2)
  have hre' : (w - 3/2).re = w.re - 3/2 := by simp
  rw [hre'] at hre
  have hwre1 : 3/10 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
  have hnw : ‖w‖ ≤ 27/10 := by
    have := norm_add_le (3/2:ℂ) (w - 3/2)
    simp only [add_sub_cancel] at this
    have h32 : ‖(3/2:ℂ)‖ = 3/2 := by norm_num
    linarith
  have hwm1' : ‖w - 1‖ ≤ 17/10 := by
    have := norm_add_le ((1/2:ℂ)) (w - 3/2)
    have e : (1/2:ℂ) + (w - 3/2) = w - 1 := by ring
    rw [e] at this
    have h12 : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
    linarith
  by_cases hw1 : w = 1
  · rw [hw1, gz_one, norm_one]; linarith
  have hz := zeta_growth_raw w (by linarith) hw1
  have hn1 : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hw1)
  have hg : ‖gz w‖ ≤ 1 + ‖w - 1‖ * (1 + ‖w‖ / w.re) := by
    rw [gz_of_ne hw1, norm_mul]
    have : ‖w - 1‖ * (1 / ‖w - 1‖) = 1 := by field_simp
    nlinarith
  have hq : ‖w‖ / w.re ≤ 9 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have : ‖w - 1‖ * (1 + ‖w‖ / w.re) ≤ 17/10 * 10 :=
    mul_le_mul hwm1' (by linarith) (by positivity) (by norm_num)
  nlinarith

/-- EXPLICIT ZetaHyp1: -ζ'/ζ(σ) ≤ 1/(σ-1) + 1760 (log 40 + 1) for 1 < σ ≤ 2. -/
theorem zetaHyp1_explicit : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re ≤ 1 / (σ - 1) + 1760 * (Real.log 40 + 1) := by
  intro σ hσ1 hσ2
  set z : ℂ := (σ:ℂ) with hz
  have hs01 : (3/2:ℂ) ≠ 1 := by norm_num
  have hgs0 : gz (3/2:ℂ) ≠ 0 := by
    rw [gz_of_ne hs01]
    refine mul_ne_zero (sub_ne_zero.mpr hs01) (riemannZeta_ne_zero_of_one_le_re ?_)
    norm_num
  have hM0 : (0:ℝ) ≤ Real.log 40 := Real.log_nonneg (by norm_num)
  have hzd : ‖z - 3/2‖ ≤ 1/2 := by
    have : z - 3/2 = ((σ - 3/2 : ℝ) : ℂ) := by rw [hz]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzre : z.re = σ := by simp [hz]
  have hzeros : ∀ w ∈ Metric.closedBall (3/2:ℂ) (11/20), gz w = 0 → w.re < z.re := by
    intro w hw hw0
    obtain ⟨hw1, hzw⟩ := gz_zero hw0
    exfalso
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hre := Complex.abs_re_le_norm (w - 3/2)
    have him := Complex.abs_im_le_norm (w - 3/2)
    have hre' : (w - 3/2).re = w.re - 3/2 := by simp
    have him' : (w - 3/2).im = w.im := by simp
    rw [hre'] at hre; rw [him'] at him
    have hwr : 9/10 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
    have hwi : |w.im| ≤ 11/10 := by linarith
    rcases lt_or_ge w.re 1 with hl | hg
    · exact KK.core_zero_free_910_1110 w hwr hl hwi hzw
    · exact riemannZeta_ne_zero_of_one_le_re hg hzw
  obtain ⟨hA, -⟩ := landau_entire (r1 := 1/2) (r2 := 11/20) (R := 6/5) (by norm_num) (by norm_num)
    (by norm_num) gz_differentiable hgs0 hM0 gz_disk_bound_real hzd hzeros
  have hconst : (8 * (Real.log 40 + 1) * (11/20) / (11/20 - 1/2) ^ 2 : ℝ)
      = 1760 * (Real.log 40 + 1) := by norm_num; ring
  rw [hconst] at hA
  have hz1 : z ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hzre] at this; simp at this; linarith
  have hzz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hzre]; linarith)
  have hrel := gz_logderiv hz1 hzz
  have hlog : (-deriv riemannZeta z / riemannZeta z).re = (-deriv gz z / gz z).re + (1 / (z - 1)).re := by
    rw [hrel]; simp
  have hr : (1 / (z - 1)).re = 1 / (σ - 1) := by
    have : (1 / (z - 1)) = ((1 / (σ - 1) : ℝ) : ℂ) := by rw [hz]; push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hlog, hr]; linarith

lemma zeta_landau_core_explicit : ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
      ≤ (1760 * 22 + 1) * Real.log |γ| ∧
    ∀ β : ℝ, |3/2 - β| ≤ 11/20 → β < σ → riemannZeta ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
      (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ (1760 * 22 + 1) * Real.log |γ| - 1 / (σ - β) := by
  intro γ hγ σ hσ1 hσ2
  set s0 : ℂ := (3/2:ℂ) + (γ:ℂ) * Complex.I with hs0
  set z : ℂ := (σ:ℂ) + (γ:ℂ) * Complex.I with hz
  obtain ⟨hl2, hM0, hlM⟩ := log_bounds2 γ hγ
  have hγ0 : 0 < |γ| := by linarith
  have hs01 : s0 ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs0] at this; norm_num at this
  have hgs0 : gz s0 ≠ 0 := by
    rw [gz_of_ne hs01]
    refine mul_ne_zero (sub_ne_zero.mpr hs01) (riemannZeta_ne_zero_of_one_le_re ?_)
    simp [hs0]; norm_num
  have hzs : z - s0 = ((σ - 3/2 : ℝ) : ℂ) := by rw [hz, hs0]; push_cast; ring
  have hzd : ‖z - s0‖ ≤ 1/2 := by
    rw [hzs, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzre : z.re = σ := by simp [hz]
  have hzeros : ∀ w ∈ Metric.closedBall s0 (11/20), gz w = 0 → w.re < z.re := by
    intro w _ hw0
    obtain ⟨_, hzw⟩ := gz_zero hw0
    rw [hzre]
    by_contra hc
    exact riemannZeta_ne_zero_of_one_le_re (by linarith) hzw
  obtain ⟨hA, hB⟩ := landau_entire (r1 := 1/2) (r2 := 11/20) (R := 6/5) (by norm_num) (by norm_num)
    (by norm_num) gz_differentiable hgs0 hM0 (gz_disk_bound2 γ hγ) hzd hzeros
  have hconst : (8 * (Real.log (3200 * |γ| ^ 2) + 1) * (11/20) / (11/20 - 1/2) ^ 2 : ℝ)
      = 1760 * (Real.log (3200 * |γ| ^ 2) + 1) := by norm_num; ring
  rw [hconst] at hA hB
  have hz1 : z ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp [hz] at this; rw [this] at hγ; simp at hγ; linarith
  have hzz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hzre]; linarith)
  have hrel := gz_logderiv hz1 hzz
  have hlog : (-deriv riemannZeta z / riemannZeta z).re = (-deriv gz z / gz z).re + (1 / (z - 1)).re := by
    rw [hrel]; simp
  have hr1 : (1 / (z - 1)).re ≤ 1/2 := by
    have h1 : |γ| ≤ ‖z - 1‖ := by
      have := Complex.abs_im_le_norm (z - 1); simpa [hz] using this
    have h2 : (1 / (z - 1)).re ≤ ‖1 / (z - 1)‖ := Complex.re_le_norm _
    rw [norm_div, norm_one] at h2
    have h3 : 1 / ‖z - 1‖ ≤ 1/2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hKM : 1760 * (Real.log (3200 * |γ| ^ 2) + 1) ≤ 1760 * 22 * Real.log |γ| := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [hlog]; nlinarith
  · intro β hβ hβσ hβz
    set ρ : ℂ := (β:ℂ) + (γ:ℂ) * Complex.I with hρ
    have hρs : ρ - s0 = ((β - 3/2 : ℝ) : ℂ) := by rw [hρ, hs0]; push_cast; ring
    have hρm : ρ ∈ Metric.closedBall s0 (11/20) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hρs, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact hβ
    have hρ0 : gz ρ = 0 := by
      have hρ1 : ρ ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp [hρ] at this; rw [this] at hγ; simp at hγ; linarith
      rw [gz_of_ne hρ1, hβz, mul_zero]
    have hb := hB ρ hρm hρ0
    have hzr : z - ρ = ((σ - β : ℝ) : ℂ) := by rw [hz, hρ]; push_cast; ring
    have hre1 : (1 / (z - ρ)).re = 1 / (σ - β) := by
      rw [hzr, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre1] at hb
    rw [hlog]; nlinarith

theorem zeta_zero_free_explicit_of (C1 C3 C4 : ℝ)
    (h1 : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re ≤ 1 / (σ - 1) + C1)
    (h3 : ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ β : ℝ, 1 < σ → σ ≤ 2 → β < σ →
      riemannZeta ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
      (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ C3 * Real.log |γ| - 1 / (σ - β))
    (h4 : ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ C4 * Real.log |γ|) :
    ∀ σ t : ℝ, 2 ≤ |t| → 1 - (1 / (14 * (6 * |C1| + 4 * |C3| + 2 * |C4| + 1))) / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  set K : ℝ := 6 * |C1| + 4 * |C3| + 2 * |C4| + 1 with hK
  have hK1 : 1 ≤ K := by
    have := abs_nonneg C1; have := abs_nonneg C3; have := abs_nonneg C4; linarith
  have hKpos : 0 < K := by linarith
  intro β t ht hβ hz
  have hlog2 : (1:ℝ)/2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL2 : Real.log 2 ≤ Real.log |t| := Real.log_le_log (by norm_num) ht
  set L := Real.log |t| with hL
  have hLpos : 0 < L := by linarith
  by_cases hb1 : 1 ≤ β
  · exact riemannZeta_ne_zero_of_one_le_re (s := (β:ℂ) + (t:ℂ) * Complex.I) (by simpa using hb1) hz
  push Not at hb1
  set a : ℝ := 1 / (2 * K * L) with ha
  have hapos : 0 < a := by positivity
  have hKL : 0 < K * L := by positivity
  have hσ1 : 1 < 1 + a := by linarith
  have hale : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]; nlinarith
  set σ : ℝ := 1 + a with hσ
  have hσ2 : σ ≤ 2 := by linarith
  have hβσ : β < σ := by linarith
  have e3 := logderiv_341 (σ := σ) (by linarith) t
  have hA := h1 σ (by linarith) hσ2
  have hB := h3 t ht σ β (by linarith) hσ2 hβσ hz
  have ht2 : 2 ≤ |2 * t| := by rw [abs_mul]; norm_num; linarith
  have hD := h4 (2*t) ht2 σ (by linarith) hσ2
  have hlog2t : Real.log |2 * t| ≤ 2 * L := by
    rw [abs_mul, Real.log_mul (by norm_num) (by positivity)]
    have : |(2:ℝ)| = 2 := by norm_num
    rw [this]; linarith
  have hsub : σ - 1 = a := by rw [hσ]; ring
  have hinv : 1 / (σ - 1) = 2 * K * L := by rw [hsub, ha]; field_simp
  rw [hinv] at hA
  have hd : 0 < σ - β := by linarith
  have hC1 : C1 ≤ 2 * |C1| * L := by
    have := le_abs_self C1; have := abs_nonneg C1; nlinarith
  have hC3 : C3 * L ≤ |C3| * L := mul_le_mul_of_nonneg_right (le_abs_self C3) hLpos.le
  have hC4 : C4 * Real.log |2 * t| ≤ |C4| * (2 * L) := by
    calc C4 * Real.log |2 * t| ≤ |C4| * Real.log |2 * t| :=
          mul_le_mul_of_nonneg_right (le_abs_self C4) (by linarith [Real.log_nonneg (show (1:ℝ) ≤ |2*t| by linarith)])
      _ ≤ |C4| * (2 * L) := mul_le_mul_of_nonneg_left hlog2t (abs_nonneg _)
  have hKe : K * L = 6 * |C1| * L + 4 * |C3| * L + 2 * |C4| * L + L := by rw [hK]; ring
  have hq : 4 * (1 / (σ - β)) ≤ 7 * K * L := by nlinarith
  have hqd : 4 ≤ 7 * K * L * (σ - β) := by
    have h1' : (1 / (σ - β)) * (σ - β) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hq hd.le]
  have hx : 1 / (14 * K) / L = 1 / (14 * K * L) := by field_simp
  rw [hx] at hβ
  have hlt : σ - β < 4 / (7 * K * L) := by
    have : 4 / (7 * K * L) = 1 / (2 * K * L) + 1 / (14 * K * L) := by field_simp; norm_num
    rw [this]; linarith
  rw [lt_div_iff₀ (by positivity)] at hlt
  nlinarith


theorem zetaHyp3_explicit : ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ β : ℝ, 1 < σ → σ ≤ 2 → β < σ →
    riemannZeta ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
    (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
      ≤ ((1760 * 22 + 1) + 40) * Real.log |γ| - 1 / (σ - β) := by
  intro γ hγ σ β h1 h2 hβσ hβz
  obtain ⟨hl2, _, _⟩ := log_bounds2 γ hγ
  obtain ⟨hA, hB⟩ := zeta_landau_core_explicit γ hγ σ h1 h2
  by_cases hβ : |3/2 - β| ≤ 11/20
  · have := hB β hβ hβσ hβz
    have : 0 ≤ 40 * Real.log |γ| := by linarith
    nlinarith
  · have hβ' : β < 19/20 := by
      by_contra hc; push_neg at hc
      exact hβ (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hpos : 0 < σ - β := by linarith
    have hinv : 1 / (σ - β) ≤ 20 := by
      rw [div_le_iff₀ hpos]; linarith
    nlinarith

/-- EXPLICIT de la Vallée-Poussin zero-free region. -/
theorem zeta_zero_free_region_explicit :
    ∀ σ t : ℝ, 2 ≤ |t| →
      1 - (1 / (14 * (6 * |1760 * (Real.log 40 + 1)| + 4 * |((1760 * 22 + 1) + 40 : ℝ)|
        + 2 * |(1760 * 22 + 1 : ℝ)| + 1))) / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 :=
  zeta_zero_free_explicit_of _ _ _ zetaHyp1_explicit zetaHyp3_explicit
    (fun γ hγ σ h1 h2 => (zeta_landau_core_explicit γ hγ σ h1 h2).1)

/-- A clean numeric floor for the explicit constant: c ≥ 1/(14·(6·1760·(log 40+1) + 232567)) > 1/30000000. -/
theorem dvp_explicit_simple : ∀ σ t : ℝ, 2 ≤ |t| → 1 - (1 / 30000000) / Real.log |t| < σ →
    riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  intro σ t ht hσ
  apply zeta_zero_free_region_explicit σ t ht
  have hl40 : Real.log 40 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) (by linarith : (2.7:ℝ) ≤ Real.exp 1) 4]
  have hl0 : 0 ≤ Real.log 40 := Real.log_nonneg (by norm_num)
  have hL : 0 < Real.log |t| := Real.log_pos (by linarith)
  have e1 : |1760 * (Real.log 40 + 1)| = 1760 * (Real.log 40 + 1) := abs_of_nonneg (by positivity)
  have e2 : |((1760 * 22 + 1) + 40 : ℝ)| = (1760 * 22 + 1) + 40 := abs_of_nonneg (by norm_num)
  have e3 : |(1760 * 22 + 1 : ℝ)| = 1760 * 22 + 1 := abs_of_nonneg (by norm_num)
  rw [e1, e2, e3]
  have hK : 14 * (6 * (1760 * (Real.log 40 + 1)) + 4 * ((1760 * 22 + 1) + 40) + 2 * (1760 * 22 + 1) + 1)
      ≤ 30000000 := by nlinarith
  have hKp : 0 < 14 * (6 * (1760 * (Real.log 40 + 1)) + 4 * ((1760 * 22 + 1) + 40) + 2 * (1760 * 22 + 1) + 1) := by
    positivity
  have : 1 / 30000000 ≤ 1 / (14 * (6 * (1760 * (Real.log 40 + 1)) + 4 * ((1760 * 22 + 1) + 40)
      + 2 * (1760 * 22 + 1) + 1)) := one_div_le_one_div_of_le hKp hK
  have : (1 / 30000000) / Real.log |t| ≤ (1 / (14 * (6 * (1760 * (Real.log 40 + 1)) + 4 * ((1760 * 22 + 1) + 40)
      + 2 * (1760 * 22 + 1) + 1))) / Real.log |t| := div_le_div_of_nonneg_right this hL.le
  linarith


end DV


lemma conjA_cpow_aux (n : ℕ) (s : ℂ) :
    (1 : ℂ) / (n : ℂ) ^ (starRingEnd ℂ s) = starRingEnd ℂ (1 / (n : ℂ) ^ s) := by
  have hx : ((n : ℂ)).arg ≠ Real.pi := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp]
    rw [Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_pos.ne
  rw [Complex.cpow_conj _ _ hx, Complex.conj_natCast, map_div₀, map_one]

lemma conjA_zeta_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  have hs' : 1 < (starRingEnd ℂ s).re := by simpa using hs
  rw [zeta_eq_tsum_one_div_nat_cpow hs, zeta_eq_tsum_one_div_nat_cpow hs', Complex.conj_tsum]
  apply tsum_congr
  intro n
  exact conjA_cpow_aux n s

lemma conjA_conj_ne_one {s : ℂ} (hs : s ≠ 1) : starRingEnd ℂ s ≠ 1 := by
  intro h
  apply hs
  simpa using congrArg (starRingEnd ℂ) h

lemma conjA_diff (s : ℂ) (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun z => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z))) s := by
  have h1 := (differentiableAt_riemannZeta (conjA_conj_ne_one hs)).conj_conj
  rw [Complex.conj_conj] at h1
  exact h1

lemma conjA_analytic :
    AnalyticOnNhd ℂ (fun z => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z))) {1}ᶜ := by
  have hd : DifferentiableOn ℂ (fun z => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z))) {1}ᶜ := by
    intro s hs
    exact (conjA_diff s (Set.mem_compl_singleton_iff.mp hs)).differentiableWithinAt
  exact hd.analyticOnNhd isOpen_compl_singleton

lemma conjA_preconnected : IsPreconnected ({1} : Set ℂ)ᶜ := by
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  exact (isConnected_compl_singleton_of_one_lt_rank hr (1 : ℂ)).isPreconnected

lemma conjA_eventually_eq :
    Filter.EventuallyEq (nhds (2 : ℂ))
      (fun z => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z))) riemannZeta := by
  have hev : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
    (Complex.continuous_re.tendsto (2 : ℂ)).eventually
      (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
  filter_upwards [hev] with z hz
  have hzc := conjA_zeta_of_one_lt hz
  show starRingEnd ℂ (riemannZeta (starRingEnd ℂ z)) = riemannZeta z
  rw [hzc, Complex.conj_conj]

lemma conjA_off_one (s : ℂ) (hs : s ≠ 1) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  have hg : AnalyticOnNhd ℂ riemannZeta {1}ᶜ :=
    differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton
  have hEq : Set.EqOn (fun z => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z))) riemannZeta
      ({1} : Set ℂ)ᶜ :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq conjA_analytic hg conjA_preconnected
      (show (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ by norm_num) conjA_eventually_eq
  have h2 : starRingEnd ℂ (riemannZeta (starRingEnd ℂ s)) = riemannZeta s :=
    hEq (Set.mem_compl_singleton_iff.mpr hs)
  have := congrArg (starRingEnd ℂ) h2
  rwa [Complex.conj_conj] at this

lemma conjA_zeta_one_real :
    starRingEnd ℂ (riemannZeta 1) = riemannZeta 1 := by
  have hlog : Complex.log (4 * (Real.pi : ℂ)) = ((Real.log (4 * Real.pi) : ℝ) : ℂ) := by
    have h4 : (4 * (Real.pi : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h4]
    exact (Complex.ofReal_log (x := 4 * Real.pi) (by positivity)).symm
  rw [riemannZeta_one, hlog]
  rw [map_div₀, map_sub, Complex.conj_ofReal, Complex.conj_ofReal, map_ofNat]

theorem riemannZeta_conj (s : ℂ) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  by_cases hs : s = 1
  · subst hs
    rw [map_one]
    exact conjA_zeta_one_real.symm
  · exact conjA_off_one s hs

theorem zeta_zero_iff_completed_zero_of_re_pos {s : ℂ} (h : 0 < s.re) :
    riemannZeta s = 0 ↔ completedRiemannZeta s = 0 := by
  have hs : s ≠ 0 := by
    intro h0
    rw [h0] at h
    simp at h
  have hg : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h
  rw [riemannZeta_def_of_ne_zero hs]
  constructor
  · intro h1
    rcases div_eq_zero_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 hg
  · intro h1
    rw [h1, zero_div]


theorem completedRiemannZeta_ne_zero_of_one_le_re {s : ℂ} (h : 1 ≤ s.re) :
    completedRiemannZeta s ≠ 0 := by
  intro h0
  have hpos : 0 < s.re := lt_of_lt_of_le zero_lt_one h
  have hz : riemannZeta s = 0 :=
    (zeta_zero_iff_completed_zero_of_re_pos hpos).mpr h0
  exact riemannZeta_ne_zero_of_one_le_re h hz


-- Mathlib's RiemannHypothesis (printed by the kernel):
--   ∀ s, riemannZeta s = 0 → (¬∃ n, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2
-- The right-hand side below needs no adaptation: completed zeros all lie in
-- 0 < re < 1 (re ≤ 0 is excluded by the functional equation plus target 2),
-- so the restricted statement is equivalent.

theorem completed_zero_of_zeta_zero {s : ℂ} (hz : riemannZeta s = 0) (hs0 : s ≠ 0)
    (hg : Complex.Gammaℝ s ≠ 0) : completedRiemannZeta s = 0 := by
  rw [riemannZeta_def_of_ne_zero hs0] at hz
  rcases div_eq_zero_iff.mp hz with h2 | h2
  · exact h2
  · exact absurd h2 hg

theorem riemannHypothesis_iff_completed :
    RiemannHypothesis ↔
      ∀ s : ℂ, completedRiemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := by
  unfold RiemannHypothesis
  constructor
  · intro H s hΛ h0 h1
    have hz : riemannZeta s = 0 := (zeta_zero_iff_completed_zero_of_re_pos h0).mpr hΛ
    have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have h' := congrArg Complex.re hn
      simp at h'
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hne1 : s ≠ 1 := by
      intro h
      rw [h, Complex.one_re] at h1
      exact lt_irrefl _ h1
    exact H s hz hnt hne1
  · intro R s hz hnt _
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [riemannZeta_zero] at hz
      norm_num at hz
    have hg : Complex.Gammaℝ s ≠ 0 := by
      intro hg0
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hg0
      cases n with
      | zero => exact hs0 (by rw [hn]; simp)
      | succ k => exact hnt ⟨k, by rw [hn]; push_cast; ring⟩
    have hΛ : completedRiemannZeta s = 0 := completed_zero_of_zeta_zero hz hs0 hg
    have hre_lt : s.re < 1 := by
      by_contra hc
      push_neg at hc
      exact riemannZeta_ne_zero_of_one_le_re hc hz
    have hre_pos : 0 < s.re := by
      by_contra hc
      push_neg at hc
      have hΛ1 : completedRiemannZeta (1 - s) = 0 := by
        rw [completedRiemannZeta_one_sub]
        exact hΛ
      have hge : 1 ≤ (1 - s).re := by
        rw [Complex.sub_re, Complex.one_re]
        linarith
      exact completedRiemannZeta_ne_zero_of_one_le_re hge hΛ1
    exact R s hΛ hre_pos hre_lt


theorem riemannZeta_conj_zero {s : ℂ} (h : riemannZeta s = 0) :
    riemannZeta (starRingEnd ℂ s) = 0 := by
  rw [riemannZeta_conj, h, map_zero]

theorem rh_iff_upper_closed :
    RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → riemannZeta s ≠ 0 := by
  constructor
  · intro H s h1 h2 _ hz
    have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have h' := congrArg Complex.re hn
      simp at h'
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hne1 : s ≠ 1 := by
      intro h
      rw [h, Complex.one_re] at h2
      exact lt_irrefl _ h2
    have := H s hz hnt hne1
    linarith
  · intro Q
    have L : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → s.re < 1 → False := by
      intro s hz h1 h2
      by_cases him : 0 ≤ s.im
      · exact Q s h1 h2 him hz
      · push_neg at him
        have hc := riemannZeta_conj_zero hz
        refine Q (starRingEnd ℂ s) ?_ ?_ ?_ hc
        · simpa using h1
        · simpa using h2
        · simp; linarith
    rw [riemannHypothesis_iff_completed]
    intro s hΛ h0 h1
    by_contra hne
    have hz : riemannZeta s = 0 := (zeta_zero_iff_completed_zero_of_re_pos h0).mpr hΛ
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hΛ1 : completedRiemannZeta (1 - s) = 0 := by
        rw [completedRiemannZeta_one_sub]; exact hΛ
      have hre : 0 < (1 - s).re := by simp; linarith
      have hz1 := (zeta_zero_iff_completed_zero_of_re_pos hre).mpr hΛ1
      exact L (1 - s) hz1 (by simp; linarith) (by simp; linarith)
    · exact L s hz hgt h1


theorem rh_imp_quarter (H : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → riemannZeta s ≠ 0 :=
  fun s h1 h2 h3 => rh_iff_upper_closed.mp H s h1 h2 h3.le


theorem rh_iff_quarter_of_real_segment
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → riemannZeta (x : ℂ) ≠ 0) :
    RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → riemannZeta s ≠ 0 := by
  constructor
  · exact rh_imp_quarter
  · intro Q
    rw [rh_iff_upper_closed]
    intro s h1 h2 h3
    rcases h3.lt_or_eq with h | h
    · exact Q s h1 h2 h
    · have : s = ((s.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      rw [this]
      exact hreal s.re h1 h2


open Filter Topology

theorem zeta_zero_free_band (T : ℝ) :
    ∃ δ > 0, ∀ s : ℂ, |s.im| ≤ T → 1 - δ ≤ s.re → riemannZeta s ≠ 0 := by
  set K : Set ℂ := {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} with hK
  have hZ : (K ∩ riemannZetaZeros).Finite := by
    apply IsCompact.inter_riemannZetaZeros_finite
    have hb : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1 + |T|, fun s hs => ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨h0, h1, h2⟩ := hs
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ ≤ 1 + |T| := by
          have : |s.re| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
          have : |s.im| ≤ |T| := le_trans h2 (le_abs_self T)
          linarith
    have hc : IsClosed K := by
      refine IsClosed.inter (isClosed_le continuous_const Complex.continuous_re) ?_
      refine IsClosed.inter (isClosed_le Complex.continuous_re continuous_const) ?_
      exact isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    exact Metric.isCompact_of_isClosed_isBounded hc hb
  have hev : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z ∈ K ∩ riemannZetaZeros, z.re < 1 - δ := by
    rw [hZ.eventually_all]
    intro z hz
    have hz1 : z.re < 1 := by
      by_contra h
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz.2
    have : ∀ᶠ δ in 𝓝 (0:ℝ), δ < 1 - z.re := gt_mem_nhds (by linarith)
    filter_upwards [nhdsWithin_le_nhds this] with δ hδ
    linarith
  have hev2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  obtain ⟨δ, ⟨hδ, hδ1⟩, hpos⟩ := ((hev.and hev2).and self_mem_nhdsWithin).exists
  refine ⟨δ, hpos, fun s hs hre hzero => ?_⟩
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hzero
  · have hmem : s ∈ K ∩ riemannZetaZeros := by
      refine ⟨⟨?_, le_of_lt (not_le.mp h1), hs⟩, hzero⟩
      have : (0:ℝ) < δ := hpos
      linarith
    have := hδ s hmem
    linarith


theorem rh_iff_quarter_outside_band
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → riemannZeta (x : ℂ) ≠ 0) (T : ℝ) :
    ∃ δ > 0, (RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → (s.re < 1 - δ ∨ T < s.im) →
        riemannZeta s ≠ 0) := by
  obtain ⟨δ, hδ, hband⟩ := zeta_zero_free_band T
  refine ⟨δ, hδ, ?_⟩
  rw [rh_iff_quarter_of_real_segment hreal]
  constructor
  · intro Q s h1 h2 h3 _
    exact Q s h1 h2 h3
  · intro Q s h1 h2 h3
    by_cases hc : s.re < 1 - δ ∨ T < s.im
    · exact Q s h1 h2 h3 hc
    · push Not at hc
      exact hband s (by rw [abs_of_pos h3]; exact hc.2) hc.1


open Complex

theorem eta_pair_bound (s : ℂ) (hs : 0 < s.re) (a : ℝ) (ha : 0 < a) :
    ‖((a + 1 : ℝ) : ℂ) ^ (-s) - ((a : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
  have key := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => ((t : ℂ)) ^ (-s)) (f' := fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1))
    (C := ‖s‖ * a ^ (-(s.re + 1))) (a := a) (b := a + 1) ?_ ?_ (a + 1) ⟨by linarith, le_rfl⟩
  · simpa using key
  · intro t ht
    have htp : 0 < t := lt_of_lt_of_le ha ht.1
    have h := (Complex.hasStrictDerivAt_cpow_const (c := -s)
      (Complex.ofReal_mem_slitPlane.2 htp)).hasDerivAt.comp_ofReal
    exact h.hasDerivWithinAt
  · intro t ht
    have htp : 0 < t := lt_of_lt_of_le ha ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htp]
    gcongr
    have : (-s - 1).re = -(s.re + 1) := by simp; ring
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith)


noncomputable def etaT (k : ℕ) (s : ℂ) : ℂ :=
  (((2 * k + 1 : ℝ)) : ℂ) ^ (-s) - (((2 * k + 1 : ℝ) + 1 : ℝ) : ℂ) ^ (-s)

noncomputable def etaP (s : ℂ) : ℂ := ∑' k : ℕ, etaT k s

theorem etaT_bound (s : ℂ) (δ R : ℝ) (hδ : 0 < δ) (hs : δ < s.re) (hR : ‖s‖ < R) (k : ℕ) :
    ‖etaT k s‖ ≤ R * ((k : ℝ) + 1) ^ (-(δ + 1)) := by
  have hk : (0:ℝ) < 2 * k + 1 := by positivity
  have h1 := eta_pair_bound s (by linarith) (2 * k + 1) hk
  unfold etaT
  rw [norm_sub_rev]
  refine h1.trans ?_
  have e1 : (2 * (k:ℝ) + 1) ^ (-(s.re + 1)) ≤ (2 * (k:ℝ) + 1) ^ (-(δ + 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
  have e2 : (2 * (k:ℝ) + 1) ^ (-(δ + 1)) ≤ ((k:ℝ) + 1) ^ (-(δ + 1)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
  have hp : 0 ≤ (2 * (k:ℝ) + 1) ^ (-(s.re + 1)) := by positivity
  calc ‖s‖ * (2 * (k:ℝ) + 1) ^ (-(s.re + 1)) ≤ R * (2 * (k:ℝ) + 1) ^ (-(s.re + 1)) := by
        gcongr
    _ ≤ R * ((k:ℝ) + 1) ^ (-(δ + 1)) := by
        have : 0 ≤ R := le_trans (norm_nonneg _) hR.le
        gcongr; exact e1.trans e2

theorem etaT_summable_bound (δ R : ℝ) (hδ : 0 < δ) :
    Summable (fun k : ℕ => R * ((k : ℝ) + 1) ^ (-(δ + 1))) := by
  apply Summable.mul_left
  have h := (Real.summable_nat_rpow (p := -(δ + 1))).2 (by linarith)
  have := (summable_nat_add_iff 1).2 h
  simpa using this

theorem etaP_differentiableOn : DifferentiableOn ℂ etaP {s : ℂ | 0 < s.re} := by
  intro z hz
  simp only [Set.mem_setOf_eq] at hz
  set δ := z.re / 2
  set R := ‖z‖ + 1
  set U : Set ℂ := {s | δ < s.re ∧ ‖s‖ < R}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hzU : z ∈ U := ⟨by simp only [δ]; linarith, by simp only [R]; linarith⟩
  have hd : DifferentiableOn ℂ etaP U := by
    apply differentiableOn_tsum_of_summable_norm (etaT_summable_bound δ R (by simp only [δ]; linarith))
    · intro k s _
      unfold etaT
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.sub
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by
          have : (0:ℝ) < 2 * k + 1 := by positivity
          exact_mod_cast this.ne'))
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by
          have : (0:ℝ) < 2 * k + 1 + 1 := by positivity
          exact_mod_cast this.ne'))
    · exact hU
    · intro k s hs
      exact etaT_bound s δ R (by simp only [δ]; linarith) hs.1 hs.2 k
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt


theorem etaP_eq_of_one_lt (s : ℂ) (hs : 1 < s.re) :
    etaP s = (1 - (2:ℂ) ^ (1 - s)) * riemannZeta s := by
  set f : ℕ → ℂ := fun n => 1 / (n : ℂ) ^ s with hfdef
  have hs0 : s ≠ 0 := by
    rintro rfl; simp at hs; linarith
  have hf : Summable f := Complex.summable_one_div_nat_cpow.2 hs
  have hz : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_cpow hs
  have heven : ∀ k : ℕ, f (2 * k) = (2:ℂ) ^ (-s) * f k := by
    intro k
    simp only [hfdef]
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Complex.cpow_neg]
    simp only [Nat.cast_ofNat, one_div]
    ring
  have hE : Summable (fun k => f (2 * k)) := hf.comp_injective (fun a b h => by simpa using h)
  have hO : Summable (fun k => f (2 * k + 1)) := hf.comp_injective (fun a b h => by simpa using h)
  have hsplit := tsum_even_add_odd hE hO
  have hEsum : ∑' k, f (2 * k) = (2:ℂ) ^ (-s) * riemannZeta s := by
    rw [hz, ← tsum_mul_left]
    exact tsum_congr heven
  have hf0 : f (2 * 0) = 0 := by
    simp [hfdef, Complex.zero_cpow hs0]
  have hshift : ∑' k, f (2 * (k + 1)) = ∑' k, f (2 * k) := by
    have := (hE.tsum_eq_zero_add)
    rw [hf0, zero_add] at this
    exact this.symm
  have hE1 : Summable (fun k => f (2 * (k + 1))) := (summable_nat_add_iff 1).2 hE
  have hT : ∀ k : ℕ, etaT k s = f (2 * k + 1) - f (2 * (k + 1)) := by
    intro k
    have e1 : ((2 * (k:ℝ) + 1 : ℝ) : ℂ) = ((2 * k + 1 : ℕ) : ℂ) := by push_cast; ring
    have e2 : (((2 * (k:ℝ) + 1) + 1 : ℝ) : ℂ) = ((2 * (k + 1) : ℕ) : ℂ) := by push_cast; ring
    unfold etaT
    rw [e1, e2, Complex.cpow_neg, Complex.cpow_neg]
    simp [hfdef]
  have hP : etaP s = ∑' k, f (2 * k + 1) - ∑' k, f (2 * (k + 1)) := by
    unfold etaP
    rw [← hO.tsum_sub hE1]
    exact tsum_congr (fun k => hT k)
  have h2 : (2:ℂ) ^ (1 - s) = 2 * (2:ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  rw [hP, hshift, h2]
  linear_combination hsplit - 2 * hEsum - hz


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

theorem etaP_eq_zeta (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    etaP s = (1 - (2:ℂ) ^ (1 - s)) * riemannZeta s := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hf : AnalyticOnNhd ℂ etaP ({s : ℂ | 0 < s.re} \ {1}) :=
    (etaP_differentiableOn.mono Set.diff_subset).analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun s => (1 - (2:ℂ) ^ (1 - s)) * riemannZeta s)
      ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have d1 : DifferentiableAt ℂ (fun s : ℂ => (2:ℂ) ^ (1 - s)) z :=
      (differentiableAt_const (1:ℂ) |>.sub differentiableAt_id).const_cpow (Or.inl (by norm_num))
    exact ((differentiableAt_const (1:ℂ)).sub d1 |>.mul (differentiableAt_riemannZeta hz1)).differentiableWithinAt
  have hev : Filter.EventuallyEq (nhds (2:ℂ)) etaP (fun s => (1 - (2:ℂ) ^ (1 - s)) * riemannZeta s) := by
    have : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
      (Complex.continuous_re.tendsto (2 : ℂ)).eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
    filter_upwards [this] with z hz
    exact etaP_eq_of_one_lt z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg halfplane_ne_one_preconnected
    (show (2:ℂ) ∈ ({s : ℂ | 0 < s.re} \ {1}) from ⟨by simp, by norm_num⟩) hev ⟨h0, h1⟩


theorem riemannZeta_neg_of_mem_Ioo (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (riemannZeta x).re < 0 ∧ (riemannZeta x).im = 0 := by
  set r : ℕ → ℝ := fun k => (2 * (k:ℝ) + 1) ^ (-x) - ((2 * (k:ℝ) + 1) + 1) ^ (-x) with hr
  have hT : ∀ k : ℕ, etaT k (x:ℂ) = ((r k : ℝ) : ℂ) := by
    intro k
    have a1 : (0:ℝ) ≤ 2 * (k:ℝ) + 1 := by positivity
    have a2 : (0:ℝ) ≤ (2 * (k:ℝ) + 1) + 1 := by positivity
    unfold etaT
    simp only [hr, Complex.ofReal_sub]
    rw [Complex.ofReal_cpow a1, Complex.ofReal_cpow a2]
    simp
  have hrpos : ∀ k : ℕ, 0 < r k := by
    intro k
    have a1 : (0:ℝ) < 2 * (k:ℝ) + 1 := by positivity
    simp only [hr]
    have := Real.rpow_lt_rpow_of_neg a1 (show 2 * (k:ℝ) + 1 < (2 * (k:ℝ) + 1) + 1 by linarith)
      (show -x < 0 by linarith)
    linarith
  have hsumC : Summable (fun k => etaT k (x:ℂ)) := by
    refine Summable.of_norm_bounded (etaT_summable_bound (x/2) (‖(x:ℂ)‖ + 1) (by linarith)) ?_
    intro k
    exact etaT_bound (x:ℂ) (x/2) (‖(x:ℂ)‖ + 1) (by linarith) (by simp; linarith) (by linarith) k
  have hsumR : Summable r := by
    have : Summable (fun k => ((r k : ℝ) : ℂ)) := by simpa [hT] using hsumC
    exact Complex.summable_ofReal.1 this
  have hE : etaP (x:ℂ) = ((∑' k, r k : ℝ) : ℂ) := by
    unfold etaP
    rw [Complex.ofReal_tsum]
    exact tsum_congr hT
  have hepos : 0 < ∑' k, r k := hsumR.tsum_pos (fun k => (hrpos k).le) 0 (hrpos 0)
  have hc : (1:ℝ) < (2:ℝ) ^ (1 - x) := Real.one_lt_rpow (by norm_num) (by linarith)
  have h2 : (2:ℂ) ^ (1 - (x:ℂ)) = (((2:ℝ) ^ (1 - x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by norm_num)]
    push_cast; rfl
  have hx1 : (x:ℂ) ≠ 1 := by
    intro e; have := congrArg Complex.re e; simp at this; linarith
  have key := etaP_eq_zeta (x:ℂ) (by simpa using h0) hx1
  rw [hE, h2] at key
  have hcne : (1 - ((2:ℝ) ^ (1 - x) : ℝ) : ℂ) ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp at this; linarith
  have hz : riemannZeta (x:ℂ) = (((∑' k, r k) / (1 - (2:ℝ) ^ (1 - x)) : ℝ) : ℂ) := by
    push_cast
    rw [eq_div_iff hcne, mul_comm]
    rw [Complex.ofReal_tsum] at key
    exact key.symm
  rw [hz, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨div_neg_of_pos_of_neg hepos (by linarith), rfl⟩


theorem hreal_of_neg (x : ℝ) (h0 : 1 / 2 < x) (h1 : x < 1) : riemannZeta (x : ℂ) ≠ 0 := by
  intro hz
  have := (riemannZeta_neg_of_mem_Ioo x (by linarith) h1).1
  rw [hz] at this
  simp at this

theorem rh_iff_quarter :
    RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → riemannZeta s ≠ 0 :=
  rh_iff_quarter_of_real_segment hreal_of_neg

theorem rh_iff_quarter_outside_band_unconditional (T : ℝ) :
    ∃ δ > 0, (RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → (s.re < 1 - δ ∨ T < s.im) →
        riemannZeta s ≠ 0) :=
  rh_iff_quarter_outside_band hreal_of_neg T


namespace EM
open Complex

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

end EM
open Filter Topology in
theorem rh_iff_finite_certificates :
    RiemannHypothesis ↔ ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 0 < s.im →
      ∃ N : ℕ, 1 ≤ N ∧ ‖s‖ * (N:ℝ) ^ (-s.re) / s.re <
        ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)‖ := by
  rw [rh_iff_quarter]
  constructor
  · intro h s h1 h2 h3
    have hs1 : s ≠ 1 := by rintro rfl; simp at h2
    have hσ : 0 < s.re := by linarith
    have hz := h s h1 h2 h3
    set c := ‖riemannZeta s‖ with hc
    have cpos : 0 < c := norm_pos_iff.mpr hz
    have ht : Tendsto (fun N : ℕ => ‖s‖ * (N:ℝ) ^ (-s.re) / s.re) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => (N:ℝ) ^ (-s.re)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hσ).comp tendsto_natCast_atTop_atTop
      simpa using ((h0.const_mul ‖s‖).div_const s.re)
    obtain ⟨N0, hN0⟩ := (ht.eventually (gt_mem_nhds (half_pos cpos))).exists_forall_of_atTop
    set N := max N0 1
    have hN : 1 ≤ N := le_max_right _ _
    have hb : ‖s‖ * (N:ℝ) ^ (-s.re) / s.re < c / 2 := hN0 N (le_max_left _ _)
    refine ⟨N, hN, ?_⟩
    have hem := EM.zeta_euler_maclaurin N hN s hσ hs1
    have htail := EM.emTail_bound N hN s hσ hs1
    set M := ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
    have hM : M = riemannZeta s + EM.emTail N s := by
      rw [hem]; unfold EM.emTail; ring
    have : c - ‖EM.emTail N s‖ ≤ ‖M‖ := by
      rw [hM]
      have := norm_sub_norm_le (riemannZeta s) (-EM.emTail N s)
      rw [norm_neg, sub_neg_eq_add] at this; linarith
    linarith
  · intro h s h1 h2 h3
    have hs1 : s ≠ 1 := by rintro rfl; simp at h2
    obtain ⟨N, hN, hb⟩ := h s h1 h2 h3
    exact EM.zeta_ne_zero_of_main_gt N hN s (by linarith) hs1 hb


namespace KK
open Complex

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

theorem p32_tele (n : ℝ) (hn : 1 ≤ n) :
    (n + 1) ^ (-(3/2:ℝ)) ≤ 2 * (n ^ (-(1/2:ℝ)) - (n + 1) ^ (-(1/2:ℝ))) := by
  have hc : ContinuousOn (fun u : ℝ => u ^ (-(3/2:ℝ))) (Set.uIcc n (n+1)) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := by linarith [hu.1]
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show n ≤ n + 1 by linarith)
    (intervalIntegrable_const (c := (n + 1) ^ (-(3/2:ℝ)))) hc.intervalIntegrable
    (fun u hu => Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) hu.2 (by norm_num))
  rw [intervalIntegral.integral_const, integral_rpow (Or.inr ⟨by norm_num, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)] at hmono
  have e : -(3/2:ℝ) + 1 = -(1/2) := by norm_num
  rw [e] at hmono
  simp only [add_sub_cancel_left, smul_eq_mul, one_mul] at hmono
  linarith

theorem sum32 : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(3/2:ℝ))) ∧
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(3/2:ℝ)) ≤ 1 + 2 ^ (-(3/2:ℝ)) + 2 * 2 ^ (-(1/2:ℝ)) := by
  have hs : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(3/2:ℝ))) := by
    have h := (Real.summable_nat_rpow (p := -(3/2:ℝ))).2 (by norm_num)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  refine ⟨hs, ?_⟩
  have ht := tele_real 2 (by norm_num) (1/2) (by norm_num)
  have hsplit := hs.sum_add_tsum_nat_add 2
  have hb : ∀ k : ℕ, ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(3/2:ℝ)) ≤
      2 * (((2:ℕ):ℝ) + k) ^ (-(1/2:ℝ)) - 2 * (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-(1/2:ℝ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := p32_tele ((2:ℝ) + k) (by linarith)
    have e1 : (((k + 2 : ℕ) : ℝ)) + 1 = (2:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((2:ℕ):ℝ) + (k+1:ℕ)) = (2:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((2:ℕ):ℝ) + k) = (2:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3]
    linarith
  have hs2 : Summable (fun k : ℕ => ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(3/2:ℝ))) :=
    (summable_nat_add_iff 2).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 ((ht.1.mul_left 2).congr (fun k => by ring))
  have hR : ∑' k : ℕ, (2 * (((2:ℕ):ℝ) + k) ^ (-(1/2:ℝ)) - 2 * (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-(1/2:ℝ)))
      = 2 * 2 ^ (-(1/2:ℝ)) := by
    have : (fun k : ℕ => 2 * (((2:ℕ):ℝ) + k) ^ (-(1/2:ℝ)) - 2 * (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-(1/2:ℝ)))
        = fun k : ℕ => 2 * ((((2:ℕ):ℝ) + k) ^ (-(1/2:ℝ)) - (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-(1/2:ℝ))) := by
      funext k; ring
    rw [this, tsum_mul_left, ht.2]; push_cast; ring
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(3/2:ℝ)) = 1 := by simp
  have f1 : (((1:ℕ):ℝ) + 1) ^ (-(3/2:ℝ)) = 2 ^ (-(3/2:ℝ)) := by norm_num
  rw [f0, f1]
  linarith

theorem emTail_one_bound (s : ℂ) (h : 1/2 < s.re) (hs : s ≠ 1) :
    ‖emTail 1 s‖ ≤ ‖s‖ * ((1 + 2 ^ (-(3/2:ℝ)) + 2 * 2 ^ (-(1/2:ℝ))) / 2) := by
  have h0 : 0 < s.re := by linarith
  have hS := sum32
  have hb : ∀ k : ℕ, ‖emD (((1:ℕ):ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((k:ℝ) + 1) ^ (-(3/2:ℝ))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half (((1:ℕ):ℝ) + k) (by push_cast; linarith) s h0 hs).trans ?_
    have e : (((1:ℕ):ℝ) + k) = (k:ℝ) + 1 := by push_cast; ring
    rw [e]
    have : ((k:ℝ) + 1) ^ (-(s.re + 1)) ≤ ((k:ℝ) + 1) ^ (-(3/2:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hn := norm_nonneg s
    nlinarith
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable 1 le_rfl s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable 1 le_rfl s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn := norm_nonneg s
  have := hS.2
  nlinarith

theorem two_rpow_facts : 0 < (2:ℝ) ^ (-(1/2:ℝ)) ∧ ((2:ℝ) ^ (-(1/2:ℝ))) ^ 2 = 1/2 ∧
    (2:ℝ) ^ (-(3/2:ℝ)) = (2:ℝ) ^ (-(1/2:ℝ)) / 2 := by
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  · rw [show (-(3/2:ℝ)) = -(1/2) + -1 by norm_num, Real.rpow_add (by norm_num)]
    norm_num
    ring

/-- First certified zero-free rectangle of the core: 1/2 < σ < 1, |t| ≤ 1/2. -/
theorem core_zero_free_low (s : ℂ) (h1 : 1/2 < s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 1/2) :
    riemannZeta s ≠ 0 := by
  intro hz
  have h0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  have e := zeta_euler_maclaurin 1 le_rfl s h0 hs1
  rw [hz] at e
  have hb := emTail_one_bound s h1 hs1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1']
    field_simp
    ring
  rw [hT, norm_div] at hb
  obtain ⟨hr0, hr2, hr3⟩ := two_rpow_facts
  rw [hr3] at hb
  set r := (2:ℝ) ^ (-(1/2:ℝ))
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1'
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_le_iff₀ hn1] at hb
  have hK : 1 ≤ ‖s - 1‖ * ((1 + r / 2 + 2 * r) / 2) := by
    exact le_of_mul_le_mul_left (by nlinarith : ‖s‖ * 1 ≤ ‖s‖ * (‖s - 1‖ * ((1 + r / 2 + 2 * r) / 2))) hsn
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have him : s.im ^ 2 ≤ 1/4 := by
    have := abs_le.1 h4; nlinarith
  have hle : ‖s - 1‖ ≤ r := by
    have : ‖s - 1‖ ^ 2 ≤ r ^ 2 := by rw [hsq, hr2]; nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr0.le (by norm_num)).1 this
  have hr34 : r < 3/4 := by nlinarith
  nlinarith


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

theorem emTail_one_bound_gen (s : ℂ) (h0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail 1 s‖ ≤ ‖s‖ * ((1 + 1 / s.re) / 2) := by
  have hS := sumgen s.re h0
  have hb : ∀ k : ℕ, ‖emD (((1:ℕ):ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((k:ℝ) + 1) ^ (-(s.re+1))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half (((1:ℕ):ℝ) + k) (by push_cast; linarith) s h0 hs).trans ?_
    have e : (((1:ℕ):ℝ) + k) = (k:ℝ) + 1 := by push_cast; ring
    rw [e]
    apply le_of_eq; ring
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable 1 le_rfl s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable 1 le_rfl s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn := norm_nonneg s
  have := hS.2
  nlinarith

/-- Zero-free disc criterion: ζ(s) ≠ 0 when 0 < σ and ‖s - 1‖ (σ+1) < 2σ. -/
theorem zeta_ne_zero_of_disc (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ * (s.re + 1) < 2 * s.re) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_one_bound_gen s h0 h1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1']
    field_simp
    ring
  rw [hT, norm_div] at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1'
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_le_iff₀ hn1] at hb
  have hK : 1 ≤ ‖s - 1‖ * ((1 + 1 / s.re) / 2) := by
    exact le_of_mul_le_mul_left (by nlinarith : ‖s‖ * 1 ≤ ‖s‖ * (‖s - 1‖ * ((1 + 1 / s.re) / 2))) hsn
  have e2 : ‖s - 1‖ * ((1 + 1 / s.re) / 2) = ‖s - 1‖ * (s.re + 1) / (2 * s.re) := by
    field_simp
  rw [e2, le_div_iff₀ (by linarith)] at hK
  linarith

theorem disc_of_sq (s : ℂ) (h0 : 0 < s.re)
    (h : ((s.re - 1) ^ 2 + s.im ^ 2) * (s.re + 1) ^ 2 < (2 * s.re) ^ 2) :
    ‖s - 1‖ * (s.re + 1) < 2 * s.re := by
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hp : 0 ≤ ‖s - 1‖ * (s.re + 1) := mul_nonneg (norm_nonneg _) (by linarith)
  have : (‖s - 1‖ * (s.re + 1)) ^ 2 < (2 * s.re) ^ 2 := by rw [mul_pow, hsq]; exact h
  exact (pow_lt_pow_iff_left₀ hp (by linarith) (by norm_num)).1 this

/-- Carve: 3/4 ≤ σ < 1, |t| ≤ 4/5 is zero-free. -/
theorem core_zero_free_34 (s : ℂ) (h1 : 3/4 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 4/5) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc s (by linarith) hs1
  apply disc_of_sq s (by linarith)
  have ht : s.im ^ 2 ≤ 16/25 := by have := abs_le.1 h4; nlinarith
  have hA : 0 ≤ (s.re + 1) ^ 2 := sq_nonneg _
  have hB : ((s.re - 1) ^ 2 + s.im ^ 2) * (s.re + 1) ^ 2 ≤ ((s.re - 1) ^ 2 + 16/25) * (s.re + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hA
  have hC : ((s.re - 1) ^ 2 + 16/25) * (s.re + 1) ^ 2 < (2 * s.re) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le), mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le)) (sub_nonneg.2 h1)]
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

theorem emTail_one_bound_gen2 (s : ℂ) (h0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail 1 s‖ ≤ ‖s‖ * ((1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) / 2) := by
  have hS := sumgen s.re h0
  have hS2 := sumgen2 s.re h0
  have hb : ∀ k : ℕ, ‖emD (((1:ℕ):ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((k:ℝ) + 1) ^ (-(s.re+1))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half (((1:ℕ):ℝ) + k) (by push_cast; linarith) s h0 hs).trans ?_
    have e : (((1:ℕ):ℝ) + k) = (k:ℝ) + 1 := by push_cast; ring
    rw [e]
    apply le_of_eq; ring
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable 1 le_rfl s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable 1 le_rfl s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn := norm_nonneg s
  nlinarith

/-- Sharper disc criterion: ‖s - 1‖ (1 + 2^-(σ+1) + 2^-σ/σ) < 2 ⇒ ζ(s) ≠ 0. -/
theorem zeta_ne_zero_of_disc2 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) < 2) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_one_bound_gen2 s h0 h1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1']
    field_simp
    ring
  rw [hT, norm_div] at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1'
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_le_iff₀ hn1] at hb
  set K := 1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re
  have hK : 1 ≤ ‖s - 1‖ * (K / 2) := by
    exact le_of_mul_le_mul_left (by nlinarith : ‖s‖ * 1 ≤ ‖s‖ * (‖s - 1‖ * (K / 2))) hsn
  linarith

theorem two_rpow_34 : (2:ℝ) ^ (-(3/4:ℝ)) ≤ 3/5 := by
  have hp : 0 < (2:ℝ) ^ (-(3/4:ℝ)) := by positivity
  have h4 : ((2:ℝ) ^ (-(3/4:ℝ))) ^ 4 = 1/8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (4:ℕ) ≠ 0)
  rw [h4] at this; norm_num at this

theorem K_le_34 (σ : ℝ) (hσ : 3/4 ≤ σ) : 1 + (2:ℝ) ^ (-(σ+1)) + 2 ^ (-σ) / σ ≤ 21/10 := by
  have hx : (2:ℝ) ^ (-σ) ≤ 3/5 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_34
  have hx0 : 0 < (2:ℝ) ^ (-σ) := by positivity
  have e : (2:ℝ) ^ (-(σ+1)) = 2 ^ (-σ) / 2 := by
    rw [show -(σ+1) = -σ + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  rw [e]
  have : 2 ^ (-σ) / σ ≤ 4/5 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- Carve: 3/4 ≤ σ < 1, |t| ≤ 9/10 is zero-free. -/
theorem core_zero_free_34_910 (s : ℂ) (h1 : 3/4 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 9/10) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc2 s (by linarith) hs1
  have hK := K_le_34 s.re h1
  have hK0 : 0 < 1 + (2:ℝ) ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re := by
    have : 0 < (2:ℝ) ^ (-(s.re+1)) := by positivity
    have : 0 < (2:ℝ) ^ (-s.re) / s.re := by apply div_pos (by positivity) (by linarith)
    linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 81/100 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 20/21 := by
    have : ‖s - 1‖ ^ 2 < (20/21) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (21/10) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 20/21 * (21/10) := by nlinarith
    _ = 2 := by norm_num

/-- Carve: 9/10 ≤ σ < 1, |t| ≤ 1 is zero-free. -/
theorem core_zero_free_910_1 (s : ℂ) (h1 : 9/10 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 1) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc2 s (by linarith) hs1
  have hx : (2:ℝ) ^ (-s.re) ≤ 3/5 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_34
  have hx0 : 0 < (2:ℝ) ^ (-s.re) := by positivity
  have e : (2:ℝ) ^ (-(s.re+1)) = 2 ^ (-s.re) / 2 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have hd : 2 ^ (-s.re) / s.re ≤ 2/3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hK : 1 + (2:ℝ) ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re ≤ 59/30 := by rw [e]; linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 1 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 101/100 := by
    have : ‖s - 1‖ ^ 2 < (101/100) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (59/30) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 101/100 * (59/30) := by nlinarith
    _ < 2 := by norm_num


theorem two_rpow_35 : (2:ℝ) ^ (-(3/5:ℝ)) ≤ 33/50 := by
  have hp : 0 < (2:ℝ) ^ (-(3/5:ℝ)) := by positivity
  have h5 : ((2:ℝ) ^ (-(3/5:ℝ))) ^ 5 = 1/8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (5:ℕ) ≠ 0)
  rw [h5] at this; norm_num at this

/-- Carve: 3/5 ≤ σ < 1, |t| ≤ 7/10 is zero-free. -/
theorem core_zero_free_35_710 (s : ℂ) (h1 : 3/5 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 7/10) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc2 s (by linarith) hs1
  have hx : (2:ℝ) ^ (-s.re) ≤ 33/50 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_35
  have hx0 : 0 < (2:ℝ) ^ (-s.re) := by positivity
  have e : (2:ℝ) ^ (-(s.re+1)) = 2 ^ (-s.re) / 2 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have hd : 2 ^ (-s.re) / s.re ≤ 11/10 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hK : 1 + (2:ℝ) ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re ≤ 243/100 := by rw [e]; linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 49/100 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 81/100 := by
    have : ‖s - 1‖ ^ 2 < (81/100) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (243/100) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 81/100 * (243/100) := by nlinarith
    _ < 2 := by norm_num


theorem sumgen3 (σ : ℝ) (hσ : 0 < σ) :
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(σ+1)) ≤ 1 + 2 ^ (-(σ+1)) + 3 ^ (-(σ+1)) + 3 ^ (-σ) / σ := by
  have hs := (sumgen σ hσ).1
  have ht := tele_real 3 (by norm_num) σ hσ
  have hsplit := hs.sum_add_tsum_nat_add 3
  have hb : ∀ k : ℕ, ((((k + 3 : ℕ) : ℝ)) + 1) ^ (-(σ+1)) ≤
      1 / σ * ((((3:ℕ):ℝ) + k) ^ (-σ) - (((3:ℕ):ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele σ hσ ((3:ℝ) + k) (by linarith)
    have e1 : (((k + 3 : ℕ) : ℝ)) + 1 = (3:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((3:ℕ):ℝ) + (k+1:ℕ)) = (3:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((3:ℕ):ℝ) + k) = (3:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3, one_div_mul_eq_div]
    exact this
  have hs2 : Summable (fun k : ℕ => ((((k + 3 : ℕ) : ℝ)) + 1) ^ (-(σ+1))) :=
    (summable_nat_add_iff 3).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 (ht.1.mul_left (1 / σ))
  rw [tsum_mul_left, ht.2] at hle
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(σ+1)) = 1 := by simp
  have f1 : (((1:ℕ):ℝ) + 1) ^ (-(σ+1)) = 2 ^ (-(σ+1)) := by norm_num
  have f2 : (((2:ℕ):ℝ) + 1) ^ (-(σ+1)) = 3 ^ (-(σ+1)) := by norm_num
  rw [f0, f1, f2]
  have : 1 / σ * ((3:ℕ):ℝ) ^ (-σ) = 3 ^ (-σ) / σ := by push_cast; ring
  linarith

theorem emTail_one_bound_gen3 (s : ℂ) (h0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail 1 s‖ ≤ ‖s‖ * ((1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re) / 2) := by
  have hS := sumgen s.re h0
  have hS3 := sumgen3 s.re h0
  have hb : ∀ k : ℕ, ‖emD (((1:ℕ):ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((k:ℝ) + 1) ^ (-(s.re+1))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half (((1:ℕ):ℝ) + k) (by push_cast; linarith) s h0 hs).trans ?_
    have e : (((1:ℕ):ℝ) + k) = (k:ℝ) + 1 := by push_cast; ring
    rw [e]
    apply le_of_eq; ring
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable 1 le_rfl s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable 1 le_rfl s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn := norm_nonneg s
  nlinarith

theorem zeta_ne_zero_of_disc3 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re) < 2) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_one_bound_gen3 s h0 h1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1']
    field_simp
    ring
  rw [hT, norm_div] at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1'
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_le_iff₀ hn1] at hb
  set K := 1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re
  have hK : 1 ≤ ‖s - 1‖ * (K / 2) := by
    exact le_of_mul_le_mul_left (by nlinarith : ‖s‖ * 1 ≤ ‖s‖ * (‖s - 1‖ * (K / 2))) hsn
  linarith

theorem two_rpow_910 : (2:ℝ) ^ (-(9/10:ℝ)) ≤ 536/1000 := by
  have hp : 0 < (2:ℝ) ^ (-(9/10:ℝ)) := by positivity
  have h5 : ((2:ℝ) ^ (-(9/10:ℝ))) ^ 10 = 1/512 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (10:ℕ) ≠ 0)
  rw [h5] at this; norm_num at this

theorem three_rpow_910 : (3:ℝ) ^ (-(9/10:ℝ)) ≤ 373/1000 := by
  have hp : 0 < (3:ℝ) ^ (-(9/10:ℝ)) := by positivity
  have h5 : ((3:ℝ) ^ (-(9/10:ℝ))) ^ 10 = 1/19683 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (10:ℕ) ≠ 0)
  rw [h5] at this; norm_num at this

/-- Carve: 9/10 ≤ σ < 1, |t| ≤ 11/10 is zero-free. -/
theorem core_zero_free_910_1110 (s : ℂ) (h1 : 9/10 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 11/10) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc3 s (by linarith) hs1
  have hx : (2:ℝ) ^ (-s.re) ≤ 536/1000 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_910
  have hy : (3:ℝ) ^ (-s.re) ≤ 373/1000 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans three_rpow_910
  have hy0 : 0 < (3:ℝ) ^ (-s.re) := by positivity
  have e : (2:ℝ) ^ (-(s.re+1)) = 2 ^ (-s.re) / 2 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have e3 : (3:ℝ) ^ (-(s.re+1)) = 3 ^ (-s.re) / 3 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have hd : 3 ^ (-s.re) / s.re ≤ 415/1000 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hK : 1 + (2:ℝ) ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re ≤ 1808/1000 := by
    rw [e, e3]; linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 121/100 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 1105/1000 := by
    have : ‖s - 1‖ ^ 2 < (1105/1000) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (1808/1000) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 1105/1000 * (1808/1000) := by nlinarith
    _ < 2 := by norm_num


theorem three_rpow_34 : (3:ℝ) ^ (-(3/4:ℝ)) ≤ 44/100 := by
  have hp : 0 < (3:ℝ) ^ (-(3/4:ℝ)) := by positivity
  have h5 : ((3:ℝ) ^ (-(3/4:ℝ))) ^ 4 = 1/27 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (4:ℕ) ≠ 0)
  rw [h5] at this; norm_num at this

/-- Carve: 3/4 ≤ σ < 1, |t| ≤ 19/20 is zero-free. -/
theorem core_zero_free_34_1920 (s : ℂ) (h1 : 3/4 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 19/20) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc3 s (by linarith) hs1
  have hx : (2:ℝ) ^ (-s.re) ≤ 3/5 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_34
  have hy : (3:ℝ) ^ (-s.re) ≤ 44/100 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans three_rpow_34
  have hy0 : 0 < (3:ℝ) ^ (-s.re) := by positivity
  have e : (2:ℝ) ^ (-(s.re+1)) = 2 ^ (-s.re) / 2 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have e3 : (3:ℝ) ^ (-(s.re+1)) = 3 ^ (-s.re) / 3 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have hd : 3 ^ (-s.re) / s.re ≤ 44/75 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hK : 1 + (2:ℝ) ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re ≤ 2034/1000 := by
    rw [e, e3]; linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 361/400 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 983/1000 := by
    have : ‖s - 1‖ ^ 2 < (983/1000) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (2034/1000) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 983/1000 * (2034/1000) := by nlinarith
    _ < 2 := by norm_num

end KK

theorem rh_iff_core_above_half :
    RiemannHypothesis ↔ ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 1/2 < s.im → riemannZeta s ≠ 0 := by
  rw [rh_iff_quarter]
  refine ⟨fun h s h1 h2 h3 => h s h1 h2 (by linarith), fun h s h1 h2 h3 => ?_⟩
  rcases le_or_gt s.im (1/2) with hl | hg
  · exact KK.core_zero_free_low s h1 h2 (by rw [abs_of_pos h3]; exact hl)
  · exact h s h1 h2 hg

/-- RH reduces to the core minus the sharpest kernel-certified rectangles. -/
theorem rh_iff_core_outside_carves5 :
    RiemannHypothesis ↔ ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 1/2 < s.im →
      (s.re < 3/5 ∨ 7/10 < s.im) → (s.re < 3/4 ∨ 19/20 < s.im) → (s.re < 9/10 ∨ 11/10 < s.im) →
      riemannZeta s ≠ 0 := by
  rw [rh_iff_core_above_half]
  refine ⟨fun h s h1 h2 h3 _ _ _ => h s h1 h2 h3, fun h s h1 h2 h3 => ?_⟩
  have h0 : 0 < s.im := by linarith
  by_cases hC : s.re < 3/5 ∨ 7/10 < s.im
  · by_cases hA : s.re < 3/4 ∨ 19/20 < s.im
    · by_cases hB : s.re < 9/10 ∨ 11/10 < s.im
      · exact h s h1 h2 h3 hC hA hB
      · push_neg at hB
        exact KK.core_zero_free_910_1110 s hB.1 h2 (by rw [abs_of_pos h0]; exact hB.2)
    · push_neg at hA
      exact KK.core_zero_free_34_1920 s hA.1 h2 (by rw [abs_of_pos h0]; exact hA.2)
  · push_neg at hC
    exact KK.core_zero_free_35_710 s hC.1 h2 (by rw [abs_of_pos h0]; exact hC.2)



open Complex

namespace RC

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

theorem cs_0 : ((12312677830903/12500000000000) ≤ Real.cos (355/2048) ∧ Real.cos (355/2048) ≤ (49250711475779/50000000000000)) ∧ ((2155913729673/12500000000000) ≤ Real.sin (355/2048) ∧ Real.sin (355/2048) ≤ (8623654928001/50000000000000)) := by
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
  have h8 := trig_dbl (355/4096) (6226540701769/6250000000000) (49812325652337/50000000000000) (1731229131017/20000000000000) (8656145657793/100000000000000) (24812677830903/25000000000000) (99250711475779/100000000000000) (12312677830903/12500000000000) (49250711475779/50000000000000) (2155913729673/12500000000000) (8623654928001/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/4096) = (355/2048) by norm_num] at h8
  exact h8

theorem cs_1 : ((1356141796977/1562500000000) ≤ Real.cos (2129/4096) ∧ Real.cos (2129/4096) ≤ (43396538338421/50000000000000)) ∧ ((49668520291463/100000000000000) ≤ Real.sin (2129/4096) ∧ Real.sin (2129/4096) ≤ (49668520589129/100000000000000)) := by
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

theorem cs_2 : ((4702530263527/5000000000000) ≤ Real.cos (355/1024) ∧ Real.cos (355/1024) ≤ (23512651617409/25000000000000)) ∧ ((6795538223279/20000000000000) ≤ Real.sin (355/1024) ∧ Real.sin (355/1024) ≤ (33977691258053/100000000000000)) := by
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
  have h8 := trig_dbl (355/4096) (6226540701769/6250000000000) (49812325652337/50000000000000) (1731229131017/20000000000000) (8656145657793/100000000000000) (24812677830903/25000000000000) (99250711475779/100000000000000) (12312677830903/12500000000000) (49250711475779/50000000000000) (2155913729673/12500000000000) (8623654928001/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/4096) = (355/2048) by norm_num] at h8
  have h9 := trig_dbl (355/2048) (12312677830903/12500000000000) (49250711475779/50000000000000) (2155913729673/12500000000000) (8623654928001/50000000000000) (9702530263527/10000000000000) (48512651617409/50000000000000) (4702530263527/5000000000000) (23512651617409/25000000000000) (6795538223279/20000000000000) (33977691258053/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/2048) = (355/1024) by norm_num] at h9
  exact h9

theorem cs_3 : ((3237659612521/5000000000000) ≤ Real.cos (3549/4096) ∧ Real.cos (3549/4096) ≤ (1618829959981/2500000000000)) ∧ ((76203826320409/100000000000000) ≤ Real.sin (3549/4096) ∧ Real.sin (3549/4096) ≤ (76203828198377/100000000000000)) := by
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

theorem cs_4 : ((10746358356689/25000000000000) ≤ Real.cos (2307/2048) ∧ Real.cos (2307/2048) ≤ (2686590149513/6250000000000)) ∧ ((90289821584147/100000000000000) ≤ Real.sin (2307/2048) ∧ Real.sin (2307/2048) ≤ (45144912639797/50000000000000)) := by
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

theorem cs_5 : ((167451358399/625000000000) ≤ Real.cos (5323/4096) ∧ Real.cos (5323/4096) ≤ (13396114370387/50000000000000)) ∧ ((96344050573799/100000000000000) ≤ Real.sin (5323/4096) ∧ Real.sin (5323/4096) ≤ (96344056180317/100000000000000)) := by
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

theorem cs_6 : ((700626747273/2000000000000) ≤ Real.cos (621/512) ∧ Real.cos (621/512) ≤ (4378918250157/12500000000000)) ∧ ((93663251926783/100000000000000) ≤ Real.sin (621/512) ∧ Real.sin (621/512) ≤ (23415813955611/25000000000000)) := by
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
  have h11 := trig_dbl (621/1024) (20541979682139/25000000000000) (8216792135659/10000000000000) (7124378146613/12500000000000) (2849751286027/5000000000000) (2700626747273/4000000000000) (16878918250157/25000000000000) (700626747273/2000000000000) (4378918250157/12500000000000) (93663251926783/100000000000000) (23415813955611/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/1024) = (621/512) by norm_num] at h11
  exact h11

theorem rcx2_b0 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (0) ≤ τ) (h4 : τ ≤ (1/2)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 48 (148650889/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (0) (1/2) (355/2048) (355/2048) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (355/2048) _ _ _ _ (355/2048) cs_0.1 cs_0.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (3/4) (1/2) (148650889/250000000) (707106783/1000000000) _ _ _ _ (15428/15625) (157657/1000000) (53998/15625) (7563097/2000000) (-472971/800000) (-116207/2000000) (2805042772367/1000000000000) (-102224683211/500000000000) (-7714/15625) (139732521721/500000000000) (9461975146189/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx2_b1 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1/2) ≤ τ) (h4 : τ ≤ (1)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 48 (148650889/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (1/2) (1) (2129/4096) (6934871607/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (2129/4096) _ _ _ _ (6934871607/40000000000) cs_1.1 cs_1.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (3/4) (1) (148650889/250000000) (707106783/1000000000) _ _ _ _ (896983/1000000) (441837/1000000) (3360359/1000000) (15222093/4000000) (-4833589/4000000) (-1298893/2000000) (2333967451897/1000000000000) (-80969503139/100000000000) (-227573/1000000) (225595900773/1000000000000) (2231597911837/40000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx2_b2 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (0) ≤ τ) (h4 : τ ≤ (1)) : CE2 σ τ := by
  have hr := rpow_encl σ 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (0) (1) (355/1024) (355/1024) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (355/1024) _ _ _ _ (355/1024) cs_2.1 cs_2.2 hx.1 hx.2
  exact boxE2_pt σ τ (3/4) (1) (1) (499999999/1000000000) (594603559/1000000000) _ _ _ _ (119899/125000) (141199/500000) (359697/100000) (2059583/500000) (-141199/125000) (-199601/2000000) (533993905213/250000000000) (-775415883799/1000000000000) (-119899/500000) (50170966791/500000000000) (6010407670383/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx2_b3 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1) ≤ τ) (h4 : τ ≤ (3/2)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 48 (148650889/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (1) (3/2) (3549/4096) (6932315913/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3549/4096) _ _ _ _ (6932315913/40000000000) cs_3.1 cs_3.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (3/4) (3/2) (148650889/250000000) (707106783/1000000000) _ _ _ _ (747763/1000000) (132763/200000) (6561971/2000000) (3039867/800000) (-6966173/4000000) (-300427/250000) (388980537181/250000000000) (-81447291293/50000000000) (579867/2000000) (33014466411/125000000000) (262641908085429/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx2_b4 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3/2) ≤ τ) (h4 : τ ≤ (7/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/2) (7/4) (2307/2048) (867440733/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (2307/2048) _ _ _ _ (867440733/10000000000) cs_4.1 cs_4.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (5/8) (7/4) (10131559/15625000) (707106783/1000000000) _ _ _ _ (11977/20000) (160147/200000) (1318831/400000) (1428847/400000) (-3207023/1600000) (-350917/200000) (226252224291/200000000000) (-1983628563477/1000000000000) (360671/400000) (150080025017/250000000000) (42861474316621/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx2_b5 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (7/4) ≤ τ) (h4 : τ ≤ (2)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (7/4) (2) (5323/4096) (3469352589/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5323/4096) _ _ _ _ (3469352589/40000000000) cs_5.1 cs_5.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (5/8) (2) (10131559/15625000) (707106783/1000000000) _ _ _ _ (61323/125000) (435639/500000) (6483561/2000000) (3520923/1000000) (-9199443/4000000) (-413661/200000) (73421611013/125000000000) (-2415254829233/1000000000000) (2558889/2000000) (158297660113/250000000000) (101770116910799/125000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx2_b6 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3/2) ≤ τ) (h4 : τ ≤ (2)) : CE2 σ τ := by
  have hr := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/2) (2) (621/512) (867018683/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (621/512) _ _ _ _ (867018683/5000000000) cs_6.1 cs_6.2 hx.1 hx.2
  exact boxE2_pt σ τ (5/8) (3/4) (2) (148650889/250000000) (648419779/1000000000) _ _ _ _ (283439/500000) (2574/3125) (13161811/4000000) (1509261/400000) (-2238483/1000000) (-463021/250000) (72764100211/125000000000) (-621199343837/250000000000) (4091763/4000000) (20303579731/50000000000) (197216065384521/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx2_b7 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (1) ≤ τ) (h4 : τ ≤ (3/2)) : CE2 σ τ := by
  have hr := rpow_encl σ 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (1) (3/2) (3549/4096) (6932315913/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3549/4096) _ _ _ _ (6932315913/40000000000) cs_3.1 cs_3.2 hx.1 hx.2
  exact boxE2_pt σ τ (3/4) (1) (3/2) (499999999/1000000000) (594603559/1000000000) _ _ _ _ (775853/1000000) (315377/500000) (14160811/4000000) (4049543/1000000) (-1747163/1000000) (-300387/250000) (335769839257/200000000000) (-817101118777/500000000000) (1747163/4000000) (22397624483/50000000000) (265717471457187/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx2_b8 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (3/2) ≤ τ) (h4 : τ ≤ (2)) : CE2 σ τ := by
  have hr := rpow_encl σ 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/2) (2) (621/512) (867018683/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (621/512) _ _ _ _ (867018683/5000000000) cs_6.1 cs_6.2 hx.1 hx.2
  exact boxE2_pt σ τ (3/4) (1) (2) (499999999/1000000000) (594603559/1000000000) _ _ _ _ (149457/250000) (801499/1000000) (6888207/2000000) (399431/100000) (-1154627/500000) (-7239861/4000000) (609295100101/1000000000000) (-2563355753969/1000000000000) (2105583/2000000) (235922895177/500000000000) (919238820176213/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 8000000 in
theorem rcx2 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ 1) (h3 : 0 ≤ τ) (h4 : τ ≤ (2)) : CE2 σ τ := by
  rcases le_total τ (1) with hh | hh
  · 
    rcases le_total σ (3/4) with hh | hh
    · 
      rcases le_total τ (1/2) with hh | hh
      · 
        exact rcx2_b0 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        exact rcx2_b1 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
    · 
      exact rcx2_b2 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
  · 
    rcases le_total σ (3/4) with hh | hh
    · 
      rcases le_total τ (3/2) with hh | hh
      · 
        exact rcx2_b3 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        rcases le_total σ (5/8) with hh | hh
        · 
          rcases le_total τ (7/4) with hh | hh
          · 
            exact rcx2_b4 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact rcx2_b5 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          exact rcx2_b6 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
    · 
      rcases le_total τ (3/2) with hh | hh
      · 
        exact rcx2_b7 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        exact rcx2_b8 σ τ (by linarith) (by linarith) (by linarith) (by linarith)


theorem rc_full_shot_2 : ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 0 < s.im → s.im ≤ (2) → riemannZeta s ≠ 0 := by
  intro s h1 h2 h3 h4
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  exact zeta_ne_zero_E2 s (by linarith) hs1 (rcx2 s.re s.im h1.le h2.le h3.le h4)

end RC



/-- RH reduces to the open core strictly above height (2). -/
theorem rc_rh_iff_core_above_2 :
    RiemannHypothesis ↔ ∀ s : ℂ, 1/2 < s.re → s.re < 1 → (2) < s.im → riemannZeta s ≠ 0 := by
  rw [rh_iff_quarter]
  refine ⟨fun h s h1 h2 h3 => h s h1 h2 (by linarith), fun h s h1 h2 h3 => ?_⟩
  rcases le_or_gt s.im ((2)) with hl | hg
  · exact RC.rc_full_shot_2 s h1 h2 h3 hl
  · exact h s h1 h2 hg



-- ALCHEMY: full RH swing. RH <-> no zero in the THIN core 1/2 < Re <= 1 - c/log Im, Im > 10 (c = 1/353458),
-- given the band G (= band_glue_ten's conclusion). DVP explicit region eats the rest of the core.
theorem alch_rh_iff_thin_core
    (G : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → (2:ℝ) ≤ t → t ≤ (10:ℝ) →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0) :
    RiemannHypothesis ↔ ∀ s : ℂ, 1/2 < s.re → s.re ≤ 1 - (1 / 30000000) / Real.log s.im → 10 < s.im →
      riemannZeta s ≠ 0 := by
  rw [rc_rh_iff_core_above_2]
  constructor
  · intro h s h1 h2 h3
    have hl : 0 < Real.log s.im := Real.log_pos (by linarith)
    have hc : 0 < (1 / 30000000) / Real.log s.im := div_pos (by norm_num) hl
    exact h s h1 (by linarith) (by linarith)
  · intro h s h1 h2 h3
    rcases le_or_gt s.im 10 with h4 | h4
    · have hz := G s.re s.im (by linarith) (by linarith) (by linarith) h4
      rwa [Complex.re_add_im] at hz
    rcases le_or_gt s.re (1 - (1 / 30000000) / Real.log s.im) with h5 | h5
    · exact h s h1 h5 h4
    · have habs : |s.im| = s.im := abs_of_pos (by linarith)
      have hz := DV.dvp_explicit_simple s.re s.im (by rw [habs]; linarith) (by rw [habs]; exact h5)
      rwa [Complex.re_add_im] at hz

theorem alch_rh_of_thin_core
    (G : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → (2:ℝ) ≤ t → t ≤ (10:ℝ) →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H : ∀ s : ℂ, 1/2 < s.re → s.re ≤ 1 - (1 / 30000000) / Real.log s.im → 10 < s.im → riemannZeta s ≠ 0) :
    RiemannHypothesis :=
  (alch_rh_iff_thin_core G).mpr H

#print axioms alch_rh_iff_thin_core
#print axioms alch_rh_of_thin_core
