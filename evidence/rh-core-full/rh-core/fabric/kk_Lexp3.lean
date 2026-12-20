import Mathlib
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


open Filter Topology in
/-- THE FULL FLOOR: one fixed ε > 0 such that zeta has NO zero with 0 < Re s < 1 and |Im s| < ε -
    the whole critical strip, critical line included, is zero-free near the real axis. -/
theorem strip_floor_zero_free :
    ∃ ε > 0, ∀ s : ℂ, 0 < s.re → s.re < 1 → |s.im| < ε → riemannZeta s ≠ 0 := by
  set K : Set ℂ := {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ 1} with hK
  have hZ : (K ∩ riemannZetaZeros).Finite := by
    apply IsCompact.inter_riemannZetaZeros_finite
    have hb : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨2, fun s hs => ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨h0, h1, h2⟩ := hs
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ ≤ 2 := by
          have : |s.re| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
          linarith
    have hc : IsClosed K := by
      refine IsClosed.inter (isClosed_le continuous_const Complex.continuous_re) ?_
      refine IsClosed.inter (isClosed_le Complex.continuous_re continuous_const) ?_
      exact isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    exact Metric.isCompact_of_isClosed_isBounded hc hb
  set S := {s : ℂ | s ∈ K ∩ riemannZetaZeros ∧ 0 < s.re ∧ s.re < 1}
  have hS : S.Finite := hZ.subset (fun s hs => hs.1)
  have him : ∀ z ∈ S, 0 < |z.im| := by
    intro z hz
    rcases hz with ⟨⟨-, hzz⟩, h0, h1⟩
    rw [abs_pos]
    intro hi
    have hreal : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi])
    have := (riemannZeta_neg_of_mem_Ioo z.re h0 h1).1
    have hz0 : riemannZeta z = 0 := hzz
    rw [hreal] at hz0
    rw [hz0] at this
    simp at this
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z ∈ S, ε < |z.im| := by
    rw [hS.eventually_all]
    intro z hz
    exact eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (him z hz))
  obtain ⟨ε, hε, hεpos⟩ := ((hev.and (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos))).and
    self_mem_nhdsWithin).exists
  refine ⟨ε, hεpos, fun s h0 h1 hs hz => ?_⟩
  have hmem : s ∈ S := ⟨⟨⟨h0.le, h1.le, (hs.trans hε.2).le⟩, hz⟩, h0, h1⟩
  exact absurd (hε.1 s hmem) (not_lt.mpr hs.le)


/-- the zeros counted: 0 < Re < 1, 0 < Im ≤ T -/
def zset (T : ℝ) : Set ℂ :=
  {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0}

noncomputable def Nz (T : ℝ) : ℕ := (zset T).ncard

theorem zset_finite (T : ℝ) : (zset T).Finite := by
  set K : Set ℂ := {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ |T|} with hK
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
          linarith
    have hc : IsClosed K := by
      refine IsClosed.inter (isClosed_le continuous_const Complex.continuous_re) ?_
      refine IsClosed.inter (isClosed_le Complex.continuous_re continuous_const) ?_
      exact isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    exact Metric.isCompact_of_isClosed_isBounded hc hb
  refine hZ.subset ?_
  rintro s ⟨h1, h2, h3, h4, h5⟩
  refine ⟨⟨h1.le, h2.le, ?_⟩, h5⟩
  rw [abs_of_pos h3]; exact h4.trans (le_abs_self T)

theorem Nz_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) : Nz T₁ ≤ Nz T₂ := by
  apply Set.ncard_le_ncard _ (zset_finite T₂)
  rintro s ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, h4.trans h, h5⟩

theorem Nz_floor : ∃ ε > 0, ∀ T : ℝ, T < ε → Nz T = 0 := by
  obtain ⟨ε, hε, H⟩ := strip_floor_zero_free
  refine ⟨ε, hε, fun T hT => ?_⟩
  have : zset T = ∅ := by
    ext s
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, h3, h4, h5⟩
    exact H s h1 h2 (by rw [abs_of_pos h3]; linarith) h5
  simp [Nz, this]

/-- ladder (3): from ONE window hypothesis (the Jensen output: zeros with n < Im ≤ n+1
    number ≤ C log n) the classical bound N(T) ≤ C' T log T for T ≥ 2. -/
theorem Nz_TlogT_of_window
    (hwin : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → (Nz ((n:ℝ)+1) : ℝ) ≤ Nz n + C * Real.log n) :
    ∃ C' : ℝ, ∀ T : ℝ, 2 ≤ T → (Nz T : ℝ) ≤ C' * T * Real.log T := by
  obtain ⟨C0, hC0⟩ := hwin
  set C := max C0 0 with hCdef
  have hC : 0 ≤ C := le_max_right _ _
  have hwin' : ∀ n : ℕ, 2 ≤ n → (Nz ((n:ℝ)+1) : ℝ) ≤ Nz n + C * Real.log n := by
    intro n hn
    have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have := hC0 n hn
    nlinarith [le_max_left C0 0]
  have hind : ∀ k : ℕ, (Nz ((k+2 : ℕ):ℝ) : ℝ) ≤ Nz 2 + C * ((k+2:ℕ):ℝ) * Real.log ((k+2:ℕ):ℝ) := by
    intro k
    induction k with
    | zero =>
      have : 0 ≤ C * ((0+2:ℕ):ℝ) * Real.log ((0+2:ℕ):ℝ) := by
        apply mul_nonneg (mul_nonneg hC (by positivity)); apply Real.log_nonneg; norm_num
      norm_num at this ⊢; linarith
    | succ k ih =>
      have h1 := hwin' (k+2) (by omega)
      have e : (((k+1+2 : ℕ)) : ℝ) = ((k+2 : ℕ):ℝ) + 1 := by push_cast; ring
      rw [e]
      have hlk : Real.log ((k+2:ℕ):ℝ) ≤ Real.log (((k+2:ℕ):ℝ)+1) :=
        Real.log_le_log (by positivity) (by linarith)
      have hl0 : 0 ≤ Real.log ((k+2:ℕ):ℝ) := Real.log_nonneg (by push_cast; linarith)
      have : C * ((k+2:ℕ):ℝ) * Real.log ((k+2:ℕ):ℝ) + C * Real.log ((k+2:ℕ):ℝ)
          ≤ C * (((k+2:ℕ):ℝ)+1) * Real.log (((k+2:ℕ):ℝ)+1) := by
        have hp : (0:ℝ) ≤ ((k+2:ℕ):ℝ) + 1 := by positivity
        have := mul_le_mul_of_nonneg_left hlk (mul_nonneg hC hp)
        nlinarith
      linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(Nz 2 : ℝ) / Real.log 2 + 4 * C, fun T hT => ?_⟩
  have hTlog : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hlT : 0 < Real.log T := lt_of_lt_of_le hl2 hTlog
  have hn2 : 2 ≤ ⌈T⌉₊ := by
    have : (2:ℝ) ≤ ⌈T⌉₊ := le_trans hT (Nat.le_ceil T)
    exact_mod_cast this
  obtain ⟨k, hk⟩ : ∃ k, ⌈T⌉₊ = k + 2 := ⟨⌈T⌉₊ - 2, by omega⟩
  have hTn : T ≤ ((k+2:ℕ):ℝ) := by rw [← hk]; exact Nat.le_ceil T
  have hnT : ((k+2:ℕ):ℝ) < T + 1 := by rw [← hk]; exact Nat.ceil_lt_add_one (by linarith)
  have h1 := Nz_mono hTn
  have h2 := hind k
  have hn2T : ((k+2:ℕ):ℝ) ≤ 2 * T := by linarith
  have hlogn : Real.log ((k+2:ℕ):ℝ) ≤ 2 * Real.log T := by
    have : Real.log ((k+2:ℕ):ℝ) ≤ Real.log (2 * T) :=
      Real.log_le_log (by positivity) hn2T
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    linarith
  have hl0 : 0 ≤ Real.log ((k+2:ℕ):ℝ) := Real.log_nonneg (by push_cast; linarith)
  have hA : C * ((k+2:ℕ):ℝ) * Real.log ((k+2:ℕ):ℝ) ≤ 4 * C * T * Real.log T := by
    have := mul_le_mul hn2T hlogn hl0 (by linarith)
    nlinarith
  have hB : (Nz 2 : ℝ) ≤ (Nz 2 : ℝ) / Real.log 2 * T * Real.log T := by
    have hN : (0:ℝ) ≤ Nz 2 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hl2]
    have : Real.log 2 ≤ T * Real.log T := by nlinarith
    nlinarith
  have h1' : (Nz T : ℝ) ≤ Nz ((k+2:ℕ):ℝ) := by exact_mod_cast h1
  nlinarith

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


section NT
open Complex

noncomputable def bprod (zs : List ℂ) (s0 : ℂ) (R : ℝ) (w : ℂ) : ℂ :=
  (zs.map (fun ρ => ((R:ℂ)^2 - starRingEnd ℂ (ρ - s0) * (w - s0)))).prod

lemma bprod_cons (a : ℂ) (zs : List ℂ) (s0 : ℂ) (R : ℝ) (w : ℂ) :
    bprod (a :: zs) s0 R w = ((R:ℂ)^2 - starRingEnd ℂ (a - s0) * (w - s0)) * bprod zs s0 R w := by
  simp [bprod]

lemma bprod_diff (zs : List ℂ) (s0 : ℂ) (R : ℝ) : Differentiable ℂ (bprod zs s0 R) := by
  induction zs with
  | nil =>
    have : bprod [] s0 R = fun _ => (1:ℂ) := by funext w; simp [bprod]
    rw [this]; exact differentiable_const _
  | cons a zs ih =>
    have : bprod (a :: zs) s0 R =
        fun w => ((R:ℂ)^2 - starRingEnd ℂ (a - s0) * (w - s0)) * bprod zs s0 R w := by
      funext w; exact bprod_cons a zs s0 R w
    rw [this]
    exact ((differentiable_const _).sub ((differentiable_const _).mul
      (differentiable_id.sub (differentiable_const _)))).mul ih

lemma bfac_norm (a s0 u : ℂ) (R : ℝ) (hu : ‖u - s0‖ = R) :
    ‖(R:ℂ)^2 - starRingEnd ℂ (a - s0) * (u - s0)‖ = R * ‖u - a‖ := by
  have hR2 : (R:ℂ)^2 = (u - s0) * starRingEnd ℂ (u - s0) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; push_cast; ring
  have e : (R:ℂ)^2 - starRingEnd ℂ (a - s0) * (u - s0) = (u - s0) * starRingEnd ℂ (u - a) := by
    rw [hR2, map_sub, map_sub, map_sub]; ring
  rw [e, norm_mul, Complex.norm_conj, hu]

lemma bprod_sphere (zs : List ℂ) (s0 u : ℂ) (R : ℝ) (hu : ‖u - s0‖ = R) :
    ‖bprod zs s0 R u‖ = R ^ zs.length * ‖zprod zs u‖ := by
  induction zs with
  | nil => simp [bprod, zprod]
  | cons a zs ih =>
    rw [bprod_cons, zprod_cons, norm_mul, norm_mul, ih, bfac_norm a s0 u R hu, List.length_cons,
      pow_succ]
    ring

lemma bprod_center (zs : List ℂ) (s0 : ℂ) (R : ℝ) (hR : 0 ≤ R) :
    ‖bprod zs s0 R s0‖ = R ^ (2 * zs.length) := by
  induction zs with
  | nil => simp [bprod]
  | cons a zs ih =>
    rw [bprod_cons, norm_mul, ih, sub_self, mul_zero, sub_zero, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hR, List.length_cons]
    ring

/-- Jensen's count (Blaschke form): only r < R is needed. -/
theorem jensen_len {f h : ℂ → ℂ} {s0 : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf0 : f s0 ≠ 0) (hb : ∀ w ∈ Metric.closedBall s0 R, ‖f w‖ ≤ Real.exp M * ‖f s0‖)
    (zs : List ℂ) (hz : ∀ ρ ∈ zs, ‖ρ - s0‖ ≤ r) (hd : Differentiable ℂ h)
    (hfac : ∀ w, f w = zprod zs w * h w) : (R / r) ^ zs.length ≤ Real.exp M := by
  have hR : 0 < R := by linarith
  have hs0R : s0 ∈ Metric.closedBall s0 R := Metric.mem_closedBall_self hR.le
  have hmax : ‖bprod zs s0 R s0 * h s0‖ ≤ R ^ zs.length * (Real.exp M * ‖f s0‖) := by
    have hdc : DiffContOnCl ℂ (fun w => bprod zs s0 R w * h w) (Metric.ball s0 R) :=
      ((bprod_diff zs s0 R).mul hd).diffContOnCl
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun w => bprod zs s0 R w * h w)
      Metric.isBounded_ball hdc ?_ (by rw [closure_ball s0 hR.ne']; exact hs0R)
    intro u hu
    rw [frontier_ball s0 hR.ne'] at hu
    have huR : u ∈ Metric.closedBall s0 R := Metric.sphere_subset_closedBall hu
    rw [Metric.mem_sphere, dist_eq_norm] at hu
    have hfu := hb u huR
    show ‖bprod zs s0 R u * h u‖ ≤ _
    rw [norm_mul, bprod_sphere zs s0 u R hu, mul_assoc, ← norm_mul, ← hfac u]
    exact mul_le_mul_of_nonneg_left hfu (pow_nonneg hR.le _)
  have hgs0 : ‖bprod zs s0 R s0 * h s0‖ = R ^ (2 * zs.length) * ‖h s0‖ := by
    rw [norm_mul, bprod_center zs s0 R hR.le]
  have hfs0 : ‖f s0‖ ≤ r ^ zs.length * ‖h s0‖ := by
    rw [hfac s0, norm_mul]
    exact mul_le_mul_of_nonneg_right (zprod_norm_le_pow zs s0 r hr.le
      (fun ρ hρ => by rw [norm_sub_rev]; exact hz ρ hρ)) (norm_nonneg _)
  have hh0 : 0 < ‖h s0‖ := by
    apply norm_pos_iff.mpr; intro h0; apply hf0; rw [hfac s0, h0, mul_zero]
  have hRn : 0 < R ^ zs.length := pow_pos hR _
  have hrn : 0 < r ^ zs.length := pow_pos hr _
  have key : R ^ (2 * zs.length) * ‖h s0‖ ≤
      R ^ zs.length * (Real.exp M * (r ^ zs.length * ‖h s0‖)) := by
    rw [← hgs0]; refine hmax.trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfs0 (Real.exp_pos M).le) hRn.le
  have e2 : R ^ (2 * zs.length) = R ^ zs.length * R ^ zs.length := by rw [two_mul, pow_add]
  rw [e2] at key
  have k2 : R ^ zs.length ≤ Real.exp M * r ^ zs.length := by
    have : (R ^ zs.length * ‖h s0‖) * R ^ zs.length ≤
        (R ^ zs.length * ‖h s0‖) * (Real.exp M * r ^ zs.length) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  rw [div_pow, div_le_iff₀ hrn]; exact k2

/-- Weierstrass division on a disk with Jensen's length bound; only r2 < R needed. -/
theorem factor_jensen {f : ℂ → ℂ} {s0 : ℂ} {r2 R M : ℝ} (hr2 : 0 < r2) (h2R : r2 < R)
    (hf : Differentiable ℂ f) (hf0 : f s0 ≠ 0)
    (hb : ∀ w ∈ Metric.closedBall s0 R, ‖f w‖ ≤ Real.exp M * ‖f s0‖) :
    ∃ zs : List ℂ, ∃ h : ℂ → ℂ, (∀ ρ ∈ zs, ‖ρ - s0‖ ≤ r2) ∧ Differentiable ℂ h ∧
      (∀ w ∈ Metric.closedBall s0 r2, h w ≠ 0) ∧ (∀ w, f w = zprod zs w * h w) ∧
      (R / r2) ^ zs.length ≤ Real.exp M := by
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
  have hq1 : 1 < R / r2 := by rw [lt_div_iff₀ hr2]; linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.exp M) hq1
  rcases step n with ⟨zs, h, hl, hz, hd, hfac⟩ | ⟨zs, h, hz, hd, hne, hfac⟩
  · exfalso
    have := jensen_len hr2 h2R hf0 hb zs hz hd hfac
    rw [hl] at this; linarith
  · exact ⟨zs, h, hz, hd, hne, hfac, jensen_len hr2 h2R hf0 hb zs hz hd hfac⟩

lemma gz_center_ne (γ : ℝ) : gz ((3/2:ℂ) + (γ:ℂ) * Complex.I) ≠ 0 := by
  have hs01 : (3/2:ℂ) + (γ:ℂ) * Complex.I ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; norm_num at this
  rw [gz_of_ne hs01]
  refine mul_ne_zero (sub_ne_zero.mpr hs01) (riemannZeta_ne_zero_of_one_le_re ?_)
  simp; norm_num

lemma zeta_disk_count (γ : ℝ) (hγ : 2 ≤ |γ|) (S : Set ℂ)
    (hS : ∀ w ∈ S, ‖w - ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖ ≤ 28/25 ∧ w ≠ 1 ∧ riemannZeta w = 0) :
    (S.ncard : ℝ) * Real.log (15/14) ≤ Real.log (3200 * |γ| ^ 2) := by
  obtain ⟨zs, h, hz, hd, hne, hfac, hlen⟩ := factor_jensen (f := gz)
    (s0 := (3/2:ℂ) + (γ:ℂ) * Complex.I) (r2 := 28/25) (R := 6/5) (by norm_num) (by norm_num)
    gz_differentiable (gz_center_ne γ) (gz_disk_bound2 γ hγ)
  have hc : S.ncard ≤ zs.length := by
    have hsub : S ⊆ (zs.toFinset : Set ℂ) := by
      intro w hw
      obtain ⟨h1, h2, h3⟩ := hS w hw
      have h0 : gz w = 0 := by rw [gz_of_ne h2, h3, mul_zero]
      rw [hfac] at h0
      rw [List.coe_toFinset, Set.mem_setOf_eq]
      rcases mul_eq_zero.mp h0 with h4 | h4
      · exact zprod_zero_mem _ _ h4
      · exact absurd h4 (hne w (by rw [Metric.mem_closedBall, dist_eq_norm]; exact h1))
    calc S.ncard ≤ (zs.toFinset : Set ℂ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = zs.toFinset.card := Set.ncard_coe_finset _
      _ ≤ zs.length := List.toFinset_card_le zs
  have hq : (6/5:ℝ) / (28/25) = 15/14 := by norm_num
  rw [hq] at hlen
  have hl := Real.log_le_log (by positivity) hlen
  rw [Real.log_pow, Real.log_exp] at hl
  have hlq : 0 ≤ Real.log (15/14:ℝ) := Real.log_nonneg (by norm_num)
  have : (S.ncard : ℝ) ≤ zs.length := by exact_mod_cast hc
  nlinarith

lemma zeta_reflect {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) :
    riemannZeta (1 - starRingEnd ℂ s) = 0 := by
  have hc := riemannZeta_conj_zero hz
  have ht : 0 < (starRingEnd ℂ s).re := by simpa using h0
  have hΛ := (zeta_zero_iff_completed_zero_of_re_pos ht).mp hc
  have hΛ1 : completedRiemannZeta (1 - starRingEnd ℂ s) = 0 := by
    rw [completedRiemannZeta_one_sub]; exact hΛ
  have hre : 0 < (1 - starRingEnd ℂ s).re := by simp; linarith
  exact (zeta_zero_iff_completed_zero_of_re_pos hre).mpr hΛ1

def Aset (n : ℕ) : Set ℂ :=
  {s : ℂ | 1/2 ≤ s.re ∧ s.re < 1 ∧ (n:ℝ) < s.im ∧ s.im ≤ (n:ℝ) + 1 ∧ riemannZeta s = 0}

def Bset (n : ℕ) : Set ℂ :=
  {s : ℂ | 0 < s.re ∧ s.re < 1/2 ∧ (n:ℝ) < s.im ∧ s.im ≤ (n:ℝ) + 1 ∧ riemannZeta s = 0}

lemma A_sub (n : ℕ) : Aset n ⊆ zset ((n:ℝ) + 1) := by
  rintro s ⟨h1, h2, h3, h4, h5⟩
  exact ⟨by linarith, h2, lt_of_le_of_lt (Nat.cast_nonneg n) h3, h4, h5⟩

lemma B_sub (n : ℕ) : Bset n ⊆ zset ((n:ℝ) + 1) := by
  rintro s ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, by linarith, lt_of_le_of_lt (Nat.cast_nonneg n) h3, h4, h5⟩

lemma nt_norm_le (z : ℂ) (h : z.re ^ 2 + z.im ^ 2 ≤ (28/25) ^ 2) : ‖z‖ ≤ 28/25 := by
  have := Complex.sq_norm z
  rw [Complex.normSq_apply] at this
  nlinarith [norm_nonneg z]

lemma A_count (n : ℕ) (hn : 2 ≤ n) :
    ((Aset n).ncard : ℝ) * Real.log (15/14) ≤ Real.log (3200 * |(n:ℝ) + 1/2| ^ 2) := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  apply zeta_disk_count ((n:ℝ) + 1/2) (by rw [abs_of_pos (by positivity)]; linarith)
  rintro w ⟨h1, h2, h3, h4, h5⟩
  refine ⟨?_, ?_, h5⟩
  · apply nt_norm_le
    have hre : (w - ((3/2:ℂ) + (((n:ℝ) + 1/2 : ℝ) : ℂ) * Complex.I)).re = w.re - 3/2 := by simp
    have him : (w - ((3/2:ℂ) + (((n:ℝ) + 1/2 : ℝ) : ℂ) * Complex.I)).im = w.im - ((n:ℝ) + 1/2) := by
      simp
    rw [hre, him]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0:ℝ) ≤ 5/2 - w.re),
      mul_nonneg (by linarith : (0:ℝ) ≤ w.im - n) (by linarith : (0:ℝ) ≤ (n:ℝ) + 1 - w.im)]
  · intro h; rw [h] at h2; simp at h2

lemma B_le_A (n : ℕ) : (Bset n).ncard ≤ (Aset n).ncard := by
  refine Set.ncard_le_ncard_of_injOn (fun s => 1 - starRingEnd ℂ s) ?_ ?_
    ((zset_finite ((n:ℝ) + 1)).subset (A_sub n))
  · intro s hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs
    refine ⟨by simp; linarith, by simp; linarith, by simpa using h3, by simpa using h4,
      zeta_reflect h1 (by linarith) h5⟩
  · intro a _ b _ hab
    have hab' : (1:ℂ) - starRingEnd ℂ a = 1 - starRingEnd ℂ b := hab
    have : starRingEnd ℂ a = starRingEnd ℂ b := by linear_combination -hab'
    simpa using congrArg (starRingEnd ℂ) this

lemma zset_split (n : ℕ) : Nz ((n:ℝ) + 1) ≤ Nz n + (Aset n).ncard + (Bset n).ncard := by
  have hAf : (Aset n).Finite := (zset_finite ((n:ℝ) + 1)).subset (A_sub n)
  have hBf : (Bset n).Finite := (zset_finite ((n:ℝ) + 1)).subset (B_sub n)
  have hsub : zset ((n:ℝ) + 1) ⊆ zset n ∪ Aset n ∪ Bset n := by
    rintro s ⟨h1, h2, h3, h4, h5⟩
    by_cases him : s.im ≤ n
    · exact Or.inl (Or.inl ⟨h1, h2, h3, him, h5⟩)
    · push_neg at him
      by_cases hre : 1/2 ≤ s.re
      · exact Or.inl (Or.inr ⟨hre, h2, him, h4, h5⟩)
      · push_neg at hre; exact Or.inr ⟨h1, hre, him, h4, h5⟩
  unfold Nz
  have hu := Set.ncard_union_le (zset (n:ℝ)) (Aset n)
  calc (zset ((n:ℝ) + 1)).ncard ≤ (zset (n:ℝ) ∪ Aset n ∪ Bset n).ncard :=
        Set.ncard_le_ncard hsub (((zset_finite _).union hAf).union hBf)
    _ ≤ (zset (n:ℝ) ∪ Aset n).ncard + (Bset n).ncard := Set.ncard_union_le _ _
    _ ≤ (zset (n:ℝ)).ncard + (Aset n).ncard + (Bset n).ncard := by omega

/-- hwin, unconditional: zeros with n < Im ≤ n+1 number ≤ C log n. -/
theorem nt_hwin : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → (Nz ((n:ℝ)+1) : ℝ) ≤ Nz n + C * Real.log n := by
  have hL : 0 < Real.log (15/14:ℝ) := Real.log_pos (by norm_num)
  refine ⟨88 / Real.log (15/14), fun n hn => ?_⟩
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hA := A_count n hn
  have hγ : |(n:ℝ) + 1/2| = (n:ℝ) + 1/2 := abs_of_pos (by positivity)
  obtain ⟨_, _, hlb⟩ := log_bounds2 ((n:ℝ) + 1/2) (by rw [hγ]; linarith)
  rw [hγ] at hlb hA
  have hlg : Real.log ((n:ℝ) + 1/2) ≤ 2 * Real.log n := by
    have : Real.log ((n:ℝ) + 1/2) ≤ Real.log ((n:ℝ) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hAc : ((Aset n).ncard : ℝ) ≤ 44 / Real.log (15/14) * Real.log n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]; nlinarith
  have hBA : ((Bset n).ncard : ℝ) ≤ (Aset n).ncard := by exact_mod_cast B_le_A n
  have hc' : (Nz ((n:ℝ) + 1) : ℝ) ≤ Nz n + (Aset n).ncard + (Bset n).ncard := by
    exact_mod_cast zset_split n
  have : 88 / Real.log (15/14) * Real.log n = 2 * (44 / Real.log (15/14) * Real.log n) := by ring
  linarith

theorem nt_full_shot_1 : ∃ C' : ℝ, ∀ T : ℝ, 2 ≤ T → (Nz T : ℝ) ≤ C' * T * Real.log T :=
  Nz_TlogT_of_window nt_hwin

end NT


theorem nt_norm_Gamma_le {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx' : (0:ℝ) < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx']
  simp

theorem nt_Gamma_le_two {x : ℝ} (hx : 2 ≤ x) :
    Real.Gamma x ≤ Real.exp ((x + 1) * Real.log (x + 1)) := by
  have hxn : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hn1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hmono : Real.Gamma x ≤ Real.Gamma ((⌈x⌉₊ : ℝ) + 1) :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr hx)
      (Set.mem_Ici.mpr (by linarith)) (by linarith)
  rw [Real.Gamma_nat_eq_factorial] at hmono
  have hf : ((⌈x⌉₊).factorial : ℝ) ≤ (⌈x⌉₊ : ℝ) ^ ⌈x⌉₊ := by
    exact_mod_cast Nat.factorial_le_pow ⌈x⌉₊
  have hp : (⌈x⌉₊ : ℝ) ^ ⌈x⌉₊ ≤ (x + 1) ^ ⌈x⌉₊ := pow_le_pow_left₀ (by positivity) hn1.le _
  have he : (x + 1) ^ ⌈x⌉₊ = Real.exp (⌈x⌉₊ * Real.log (x + 1)) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hl : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
  have hE : Real.exp (⌈x⌉₊ * Real.log (x + 1)) ≤ Real.exp ((x + 1) * Real.log (x + 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn1.le hl)
  linarith

theorem nt_Gamma_le {x : ℝ} (hx : 1/4 ≤ x) :
    Real.Gamma x ≤ 4 * Real.exp ((x + 3) * Real.log (x + 3)) := by
  have h1 : Real.Gamma (x + 2) = (x + 1) * (x * Real.Gamma x) := by
    rw [show x + 2 = (x + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
      Real.Gamma_add_one (by linarith)]
  have h2 := nt_Gamma_le_two (x := x + 2) (by linarith)
  rw [show x + 2 + 1 = x + 3 by ring, h1] at h2
  have hg := Real.Gamma_pos_of_pos (by linarith : 0 < x)
  have h3 : 1/4 ≤ x * (x + 1) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h3) hg.le]

/-- An entire zero-free function of growth exp(B |w| log |w|) is exp(linear). -/
theorem nt_exp_linear {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hne : ∀ w, F w ≠ 0)
    {K B : ℝ} (hK : 0 < K) (hB : 0 ≤ B)
    (hb : ∀ w, ‖F w‖ ≤ K * Real.exp (B * ((‖w‖ + 5) * Real.log (‖w‖ + 5)))) :
    ∃ a : ℂ, ∀ z, F z = F 0 * Complex.exp (a * z) := by
  set L : ℂ → ℂ := fun z => deriv F z / F z with hL
  have hF0 : 0 < ‖F 0‖ := norm_pos_iff.mpr (hne 0)
  set A : ℝ := |Real.log (K / ‖F 0‖)| with hA
  have hA0 : 0 ≤ A := abs_nonneg _
  have hP : ∀ t u : ℝ, 0 ≤ t → t ≤ u → (t + 5) * Real.log (t + 5) ≤ (u + 5) * Real.log (u + 5) := by
    intro t u ht htu
    exact mul_le_mul (by linarith) (Real.log_le_log (by linarith) (by linarith))
      (Real.log_nonneg (by linarith)) (by linarith)
  have hLb : ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ, ‖z‖ ≤ R / 2 →
      ‖L z‖ ≤ 32 * (A + B * ((R + 5) * Real.log (R + 5)) + 1) / R := by
    intro R hR z hz
    set M := A + B * ((R + 5) * Real.log (R + 5)) with hM
    have hPR : 0 ≤ (R + 5) * Real.log (R + 5) :=
      mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
    have hM0 : 0 ≤ M := by rw [hM]; positivity
    have hball : ∀ w ∈ Metric.ball (0:ℂ) R, ‖F w‖ ≤ Real.exp M * ‖F 0‖ := by
      intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      calc ‖F w‖ ≤ K * Real.exp (B * ((‖w‖ + 5) * Real.log (‖w‖ + 5))) := hb w
        _ ≤ K * Real.exp (B * ((R + 5) * Real.log (R + 5))) := by
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (hP _ _ (norm_nonneg _) hw.le) hB)) hK.le
        _ = Real.exp (Real.log (K / ‖F 0‖)) * ‖F 0‖ * Real.exp (B * ((R + 5) * Real.log (R + 5))) := by
            rw [Real.exp_log (by positivity)]; field_simp
        _ ≤ Real.exp A * ‖F 0‖ * Real.exp (B * ((R + 5) * Real.log (R + 5))) := by
            gcongr; exact le_abs_self _
        _ = Real.exp M * ‖F 0‖ := by rw [hM, Real.exp_add]; ring
    have key := landau_zero_free_0 (f := F) (R := R) (r := R / 2) (M := M) (by linarith)
      (by linarith) hF.differentiableOn (fun w _ => hne w) hM0 hball hz
    have e : 8 * (M + 1) * R / (R - R / 2) ^ 2 = 32 * (M + 1) / R := by field_simp; ring
    rw [e] at key; exact key
  have hdF : Differentiable ℂ (deriv F) :=
    differentiableOn_univ.mp ((hF.differentiableOn (s := Set.univ)).deriv isOpen_univ)
  have hLd : Differentiable ℂ L := hdF.div hF hne
  have hL' : ∀ z, deriv L z = 0 := by
    intro z0
    by_contra hc
    have hd : 0 < ‖deriv L z0‖ := norm_pos_iff.mpr hc
    set C : ℝ := 32 * (A + 1 + 18 * B) with hC
    have hC0 : 0 ≤ C := by rw [hC]; positivity
    set s : ℝ := max (‖z0‖ + 5) (C / ‖deriv L z0‖ + 1) with hs
    have hs1 : ‖z0‖ + 5 ≤ s := le_max_left _ _
    have hs2 : C / ‖deriv L z0‖ + 1 ≤ s := le_max_right _ _
    have hz0 := norm_nonneg z0
    have hs0 : 1 ≤ s := by linarith
    have hCs : C < ‖deriv L z0‖ * s := by
      have : C = ‖deriv L z0‖ * (C / ‖deriv L z0‖) := by field_simp
      nlinarith
    set ρ : ℝ := s ^ 2 with hρ
    have hρ0 : 0 < ρ := by positivity
    set R : ℝ := 2 * (‖z0‖ + ρ) with hR
    have hR1 : 1 ≤ R := by nlinarith
    have hsph : ∀ w ∈ Metric.sphere z0 ρ,
        ‖L w‖ ≤ 32 * (A + B * ((R + 5) * Real.log (R + 5)) + 1) / R := by
      intro w hw
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      apply hLb R hR1
      have : ‖w‖ ≤ ‖z0‖ + ‖w - z0‖ := by
        have := norm_add_le z0 (w - z0); simpa using this
      rw [hR]; linarith
    have hCa := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ0 hLd.diffContOnCl hsph
    have hlog : Real.log (R + 5) ≤ 3 * s := by
      have h1 : R + 5 ≤ 4 * s ^ 2 := by rw [hR, hρ]; nlinarith
      have h2 : Real.log (R + 5) ≤ Real.log (4 * s ^ 2) := Real.log_le_log (by linarith) h1
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
      have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
      have h4 := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < s)
      push_cast at h2; linarith
    have hl0 : 0 ≤ Real.log (R + 5) := Real.log_nonneg (by linarith)
    have hPR : (R + 5) * Real.log (R + 5) ≤ 6 * R * (3 * s) :=
      mul_le_mul (by linarith) hlog hl0 (by linarith)
    have hinner : 32 * (A + B * ((R + 5) * Real.log (R + 5)) + 1) ≤ C * R * s := by
      have f1 : (A + 1) * 1 ≤ (A + 1) * (R * s) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      have f2 : B * ((R + 5) * Real.log (R + 5)) ≤ B * (6 * R * (3 * s)) :=
        mul_le_mul_of_nonneg_left hPR hB
      rw [hC]; nlinarith
    have hfin : 32 * (A + B * ((R + 5) * Real.log (R + 5)) + 1) / R / ρ ≤ C / s := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), hρ]
      have := mul_le_mul_of_nonneg_right hinner (by linarith : (0:ℝ) ≤ s)
      nlinarith
    have : ‖deriv L z0‖ ≤ C / s := hCa.trans hfin
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  have hLc : ∀ z, L z = L 0 := fun z => is_const_of_deriv_eq_zero hLd hL' z 0
  refine ⟨L 0, fun z => ?_⟩
  set a := L 0 with ha
  have hdF' : ∀ z, deriv F z = a * F z := by
    intro z
    have h2 : deriv F z / F z = a := hLc z
    rw [div_eq_iff (hne z)] at h2; exact h2
  have hG : ∀ z, HasDerivAt (fun x => F x * Complex.exp (-(a * x))) 0 z := by
    intro z
    have h1 := (hF z).hasDerivAt.mul (((hasDerivAt_id z).const_mul a).neg.cexp)
    convert h1 using 1
    rw [hdF' z]; simp; ring
  have hGc := is_const_of_deriv_eq_zero (fun z => (hG z).differentiableAt) (fun z => (hG z).deriv) z 0
  simp only [mul_zero, neg_zero, Complex.exp_zero, mul_one] at hGc
  rw [← hGc, mul_assoc, ← Complex.exp_add]; simp

section NT2
open Complex

noncomputable def xiF (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma xiF_diff : Differentiable ℂ xiF := by
  show Differentiable ℂ (fun s => s * (s - 1) * completedRiemannZeta₀ s + 1)
  exact ((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
    differentiable_completedZeta₀).add (differentiable_const 1)

lemma xiF_zero : xiF 0 = 1 := by simp [xiF]

lemma xiF_one : xiF 1 = 1 := by simp [xiF]

lemma xiF_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xiF s = s * (s - 1) * completedRiemannZeta s := by
  rw [completedRiemannZeta_eq, xiF]
  have : (1:ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp; ring

lemma xiF_one_sub (s : ℂ) : xiF (1 - s) = xiF s := by
  simp only [xiF, completedRiemannZeta₀_one_sub]; ring

lemma xiF_zero_mem {s : ℂ} (h : xiF s = 0) : 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 := by
  have h0 : s ≠ 0 := by rintro rfl; rw [xiF_zero] at h; norm_num at h
  have h1 : s ≠ 1 := by rintro rfl; rw [xiF_one] at h; norm_num at h
  have hΛ : completedRiemannZeta s = 0 := by
    rw [xiF_eq h0 h1] at h
    rcases mul_eq_zero.mp h with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 h0
      · exact absurd (sub_eq_zero.mp h3) h1
    · exact h2
  have hlt : s.re < 1 := by
    by_contra hc; push_neg at hc
    exact completedRiemannZeta_ne_zero_of_one_le_re hc hΛ
  have hpos : 0 < s.re := by
    by_contra hc; push_neg at hc
    have hΛ1 : completedRiemannZeta (1 - s) = 0 := by rw [completedRiemannZeta_one_sub]; exact hΛ
    exact completedRiemannZeta_ne_zero_of_one_le_re (by simp; linarith) hΛ1
  exact ⟨hpos, hlt, (zeta_zero_iff_completed_zero_of_re_pos hpos).mpr hΛ⟩

lemma xiF_bound_half {w : ℂ} (hw : 1/2 ≤ w.re) :
    ‖xiF w‖ ≤ 8 * Real.exp (2 * ((‖w‖ + 4) * Real.log (‖w‖ + 4))) := by
  have ht : 1/2 ≤ ‖w‖ := hw.trans (Complex.re_le_norm w)
  have hl0 : 0 ≤ Real.log (‖w‖ + 4) := Real.log_nonneg (by linarith)
  have hP0 : 0 ≤ (‖w‖ + 4) * Real.log (‖w‖ + 4) := mul_nonneg (by linarith) hl0
  have hE1 : 1 ≤ Real.exp ((‖w‖ + 4) * Real.log (‖w‖ + 4)) := Real.one_le_exp hP0
  have h2 : Real.exp (2 * ((‖w‖ + 4) * Real.log (‖w‖ + 4))) =
      Real.exp ((‖w‖ + 4) * Real.log (‖w‖ + 4)) * Real.exp ((‖w‖ + 4) * Real.log (‖w‖ + 4)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2]
  by_cases h1 : w = 1
  · have hx1 : ‖xiF w‖ = 1 := by rw [h1, xiF_one, norm_one]
    rw [hx1]; nlinarith
  have h0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
  have hre : 0 < w.re := by linarith
  have hG0 : Complex.Gammaℝ w ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre
  have hΛ : completedRiemannZeta w = Complex.Gammaℝ w * riemannZeta w := by
    rw [riemannZeta_def_of_ne_zero h0]; field_simp
  rw [xiF_eq h0 h1, hΛ, Complex.Gammaℝ_def]
  have hpi : ‖(Real.pi:ℂ) ^ (-w / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    simp; linarith
  have hΓ : ‖Complex.Gamma (w / 2)‖ ≤ 4 * Real.exp ((‖w‖ + 4) * Real.log (‖w‖ + 4)) := by
    have hr2 : (w / 2).re = w.re / 2 := by simp
    refine (nt_norm_Gamma_le (by rw [hr2]; linarith)).trans ?_
    rw [hr2]
    refine (nt_Gamma_le (by linarith)).trans ?_
    have hle : w.re / 2 ≤ ‖w‖ := by linarith [Complex.re_le_norm w]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul (by linarith)
      (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith))
      (by linarith))) (by norm_num)
  have hz := zeta_growth_raw w hre h1
  have hw1 : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  have hw1' : ‖w - 1‖ ≤ ‖w‖ + 1 := by
    have := norm_sub_le w 1; rw [norm_one] at this; exact this
  have hzz : ‖w - 1‖ * ‖riemannZeta w‖ ≤ 2 * (‖w‖ + 4) ^ 2 := by
    have a : ‖w‖ / w.re ≤ 2 * ‖w‖ := by rw [div_le_iff₀ hre]; nlinarith [norm_nonneg w]
    have b : ‖w - 1‖ * ‖riemannZeta w‖ ≤ ‖w - 1‖ * (1 + 1 / ‖w - 1‖ + 2 * ‖w‖) :=
      mul_le_mul_of_nonneg_left (by linarith) hw1.le
    have c : ‖w - 1‖ * (1 + 1 / ‖w - 1‖ + 2 * ‖w‖) = ‖w - 1‖ + 1 + 2 * ‖w‖ * ‖w - 1‖ := by
      field_simp
    nlinarith [norm_nonneg w, mul_le_mul_of_nonneg_left hw1' (norm_nonneg w)]
  have hcube : (‖w‖ + 4) ^ 3 ≤ Real.exp ((‖w‖ + 4) * Real.log (‖w‖ + 4)) := by
    have e : Real.exp (3 * Real.log (‖w‖ + 4)) = (‖w‖ + 4) ^ 3 := by
      rw [show (3:ℝ) * Real.log (‖w‖ + 4) = Real.log ((‖w‖ + 4) ^ 3) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    rw [← e]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hl0)
  have X : ‖w‖ * ‖w - 1‖ * ‖riemannZeta w‖ ≤ 2 * Real.exp ((‖w‖ + 4) * Real.log (‖w‖ + 4)) := by
    have h3 := mul_le_mul_of_nonneg_left hzz (norm_nonneg w)
    have h4 : ‖w‖ * (‖w‖ + 4) ^ 2 ≤ (‖w‖ + 4) ^ 3 := by
      have := sq_nonneg (‖w‖ + 4); nlinarith
    nlinarith
  have Y : ‖(Real.pi:ℂ) ^ (-w / 2)‖ * ‖Complex.Gamma (w / 2)‖ ≤
      4 * Real.exp ((‖w‖ + 4) * Real.log (‖w‖ + 4)) :=
    (mul_le_of_le_one_left (norm_nonneg _) hpi).trans hΓ
  simp only [norm_mul]
  calc ‖w‖ * ‖w - 1‖ * (‖(Real.pi:ℂ) ^ (-w / 2)‖ * ‖Complex.Gamma (w / 2)‖ * ‖riemannZeta w‖)
      = (‖w‖ * ‖w - 1‖ * ‖riemannZeta w‖) *
        (‖(Real.pi:ℂ) ^ (-w / 2)‖ * ‖Complex.Gamma (w / 2)‖) := by ring
    _ ≤ (2 * Real.exp ((‖w‖ + 4) * Real.log (‖w‖ + 4))) *
        (4 * Real.exp ((‖w‖ + 4) * Real.log (‖w‖ + 4))) :=
        mul_le_mul X Y (by positivity) (by positivity)
    _ = 8 * (Real.exp ((‖w‖ + 4) * Real.log (‖w‖ + 4)) *
        Real.exp ((‖w‖ + 4) * Real.log (‖w‖ + 4))) := by ring

lemma xiF_bound (w : ℂ) : ‖xiF w‖ ≤ 8 * Real.exp (2 * ((‖w‖ + 5) * Real.log (‖w‖ + 5))) := by
  have key : ∀ u : ℂ, 1/2 ≤ u.re → ‖u‖ ≤ ‖w‖ + 1 →
      ‖xiF u‖ ≤ 8 * Real.exp (2 * ((‖w‖ + 5) * Real.log (‖w‖ + 5))) := by
    intro u hu hun
    refine (xiF_bound_half hu).trans ?_
    have hu0 := norm_nonneg u
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (mul_le_mul (by linarith) (Real.log_le_log (by linarith) (by linarith))
        (Real.log_nonneg (by linarith)) (by positivity)) (by norm_num))) (by norm_num)
  by_cases h : 1/2 ≤ w.re
  · exact key w h (by linarith)
  · rw [← xiF_one_sub w]
    push_neg at h
    exact key (1 - w) (by simp; linarith)
      (by have := norm_sub_le (1:ℂ) w; rw [norm_one] at this; linarith)

lemma xiF_real_lower (m : ℕ) :
    ((m.factorial : ℕ) : ℝ) ≤ Real.pi ^ (m + 1) * ‖xiF (((2 * ((m:ℝ) + 1) : ℝ) : ℂ))‖ := by
  set σ : ℝ := 2 * ((m:ℝ) + 1) with hσ
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hσ2 : 2 ≤ σ := by rw [hσ]; linarith
  have h0 : (σ:ℂ) ≠ 0 := by exact_mod_cast (by linarith : σ ≠ 0)
  have h1 : (σ:ℂ) ≠ 1 := by exact_mod_cast (by linarith : σ ≠ 1)
  have hre : 0 < (σ:ℂ).re := by simp; linarith
  have hG0 : Complex.Gammaℝ (σ:ℂ) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre
  have hΛ : completedRiemannZeta (σ:ℂ) = Complex.Gammaℝ (σ:ℂ) * riemannZeta (σ:ℂ) := by
    rw [riemannZeta_def_of_ne_zero h0]; field_simp
  have hhalf : (σ:ℂ) / 2 = (m:ℂ) + 1 := by rw [hσ]; push_cast; ring
  have hpi : ‖(Real.pi:ℂ) ^ (-(σ:ℂ) / 2)‖ = (Real.pi ^ (m + 1))⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have : (-(σ:ℂ) / 2).re = -((m:ℝ) + 1) := by
      rw [show (-(σ:ℂ) / 2) = ((-((m:ℝ) + 1) : ℝ) : ℂ) by rw [hσ]; push_cast; ring,
        Complex.ofReal_re]
    rw [this, Real.rpow_neg Real.pi_pos.le,
      show ((m:ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hnσ : ‖(σ:ℂ)‖ = σ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hnσ1 : ‖(σ:ℂ) - 1‖ = σ - 1 := by
    rw [show (σ:ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hN : ‖xiF (σ:ℂ)‖ = σ * (σ - 1) * ((Real.pi ^ (m + 1))⁻¹ * (m.factorial : ℝ) *
      ‖riemannZeta (σ:ℂ)‖) := by
    rw [xiF_eq h0 h1, hΛ, Complex.Gammaℝ_def, hhalf, Complex.Gamma_nat_eq_factorial]
    simp only [norm_mul]
    rw [hpi, hnσ, hnσ1, Complex.norm_natCast]
  rw [hN]
  have hzr := (QL.zeta_real_bounds (σ := σ) (by linarith)).1
  have hzn : 1 / (σ - 1) ≤ ‖riemannZeta (σ:ℂ)‖ := hzr.trans (Complex.re_le_norm _)
  have hk : 1 ≤ (σ - 1) * ‖riemannZeta (σ:ℂ)‖ := by
    rw [div_le_iff₀ (by linarith)] at hzn; linarith
  have hpp : 0 < Real.pi ^ (m + 1) := pow_pos Real.pi_pos _
  have e : Real.pi ^ (m + 1) * (σ * (σ - 1) * ((Real.pi ^ (m + 1))⁻¹ * (m.factorial : ℝ) *
      ‖riemannZeta (σ:ℂ)‖)) = (m.factorial : ℝ) * (σ * ((σ - 1) * ‖riemannZeta (σ:ℂ)‖)) := by
    field_simp
  rw [e]
  have hf : (0:ℝ) ≤ m.factorial := by positivity
  have : 1 ≤ σ * ((σ - 1) * ‖riemannZeta (σ:ℂ)‖) := by nlinarith
  nlinarith

/-- Infinitely many zeros of zeta in the critical strip (unconditional). -/
theorem nt_full_shot_2 : Set.Infinite {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0} := by
  intro hfin
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℂ)).mp hfin.isBounded
  set r2 : ℝ := max r 1 with hr2
  have hr21 : 1 ≤ r2 := le_max_right _ _
  have hZ : ∀ w, xiF w = 0 → ‖w‖ ≤ r2 := by
    intro w hw
    have := hr (xiF_zero_mem hw)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  set R : ℝ := r2 + 1 with hR
  have hb : ∀ w ∈ Metric.closedBall (0:ℂ) R,
      ‖xiF w‖ ≤ Real.exp (Real.log 8 + 2 * ((R + 5) * Real.log (R + 5))) * ‖xiF 0‖ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [xiF_zero, norm_one, mul_one, Real.exp_add, Real.exp_log (by norm_num)]
    refine (xiF_bound w).trans ?_
    have hw0 := norm_nonneg w
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (mul_le_mul (by linarith) (Real.log_le_log (by linarith) (by linarith))
        (Real.log_nonneg (by linarith)) (by linarith)) (by norm_num))) (by norm_num)
  obtain ⟨zs, h, hz, hd, hne, hfac, -⟩ := factor_jensen (f := xiF) (s0 := 0) (r2 := r2) (R := R)
    (by linarith) (by linarith) xiF_diff (by rw [xiF_zero]; exact one_ne_zero) hb
  have hz' : ∀ ρ ∈ zs, ‖ρ‖ ≤ r2 := fun ρ hρ => by simpa using hz ρ hρ
  have hne' : ∀ w, h w ≠ 0 := by
    intro w hw0
    by_cases hw : ‖w‖ ≤ r2
    · exact hne w (by rw [Metric.mem_closedBall, dist_zero_right]; exact hw) hw0
    · exact hw (hZ w (by rw [hfac, hw0, mul_zero]))
  obtain ⟨K2, hK2⟩ := (isCompact_closedBall (0:ℂ) (r2 + 1)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  set K : ℝ := max K2 8 with hK
  have hK8 : 8 ≤ K := le_max_right _ _
  have hhb : ∀ w, ‖h w‖ ≤ K * Real.exp (2 * ((‖w‖ + 5) * Real.log (‖w‖ + 5))) := by
    intro w
    have hw0 := norm_nonneg w
    have hl : 0 ≤ Real.log (‖w‖ + 5) := Real.log_nonneg (by linarith)
    have hE : 1 ≤ Real.exp (2 * ((‖w‖ + 5) * Real.log (‖w‖ + 5))) :=
      Real.one_le_exp (by positivity)
    by_cases hw : ‖w‖ ≤ r2 + 1
    · have h1 := hK2 w (by rw [Metric.mem_closedBall, dist_zero_right]; exact hw)
      have h2 : K2 ≤ K := le_max_left _ _
      nlinarith
    · push_neg at hw
      have hp : (1:ℝ) ^ zs.length ≤ ‖zprod zs w‖ := zprod_norm_ge_pow zs w 1 (by norm_num)
        (fun ρ hρ => by have := norm_sub_norm_le w ρ; have := hz' ρ hρ; linarith)
      rw [one_pow] at hp
      have hx := xiF_bound w
      rw [hfac, norm_mul] at hx
      have hh0 := norm_nonneg (h w)
      nlinarith
  obtain ⟨a, ha⟩ := nt_exp_linear hd hne' (by linarith : (0:ℝ) < K) (by norm_num : (0:ℝ) ≤ 2) hhb
  have hH0 : 0 < ‖h 0‖ := norm_pos_iff.mpr (hne' 0)
  have hup : ∀ m : ℕ, ((m.factorial : ℕ) : ℝ) ≤
      (‖h 0‖ * Real.pi * Real.exp (zs.length * (2 + r2) + 2 * ‖a‖)) *
        (Real.pi * Real.exp (2 * zs.length + 2 * ‖a‖)) ^ m := by
    intro m
    have hlow := xiF_real_lower m
    set σ : ℝ := 2 * ((m:ℝ) + 1) with hσ
    have hσ0 : 0 ≤ σ := by positivity
    rw [hfac, norm_mul, ha, norm_mul, Complex.norm_exp] at hlow
    have hzp : ‖zprod zs (σ:ℂ)‖ ≤ (σ + r2) ^ zs.length :=
      zprod_norm_le_pow zs _ _ (by linarith) (fun ρ hρ => by
        have := norm_sub_le (σ:ℂ) ρ
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ0] at this
        linarith [hz' ρ hρ])
    have hre : (a * (σ:ℂ)).re ≤ ‖a‖ * σ := by
      have := Complex.re_le_norm (a * (σ:ℂ))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ0] at this
      exact this
    have hpw : (σ + r2) ^ zs.length ≤ Real.exp (zs.length * (σ + r2)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (σ + r2)]) _
    have e1 : Real.exp (zs.length * (σ + r2)) * Real.exp (‖a‖ * σ) =
        Real.exp (zs.length * (2 + r2) + 2 * ‖a‖) * Real.exp (2 * zs.length + 2 * ‖a‖) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hσ]; ring
    calc ((m.factorial : ℕ) : ℝ)
        ≤ Real.pi ^ (m + 1) * (‖zprod zs (σ:ℂ)‖ * (‖h 0‖ * Real.exp (a * (σ:ℂ)).re)) := hlow
      _ ≤ Real.pi ^ (m + 1) * ((σ + r2) ^ zs.length * (‖h 0‖ * Real.exp (‖a‖ * σ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hzp (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr hre) hH0.le) (by positivity) (by positivity)) (by positivity)
      _ ≤ Real.pi ^ (m + 1) * (Real.exp (zs.length * (σ + r2)) * (‖h 0‖ * Real.exp (‖a‖ * σ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpw (by positivity)) (by positivity)
      _ = (‖h 0‖ * Real.pi * Real.exp (zs.length * (2 + r2) + 2 * ‖a‖)) *
            (Real.pi * Real.exp (2 * zs.length + 2 * ‖a‖)) ^ m := by
          rw [show Real.pi ^ (m + 1) * (Real.exp (zs.length * (σ + r2)) *
              (‖h 0‖ * Real.exp (‖a‖ * σ))) = Real.pi ^ (m + 1) * ‖h 0‖ *
              (Real.exp (zs.length * (σ + r2)) * Real.exp (‖a‖ * σ)) by ring, e1]
          ring
  set A : ℝ := ‖h 0‖ * Real.pi * Real.exp (zs.length * (2 + r2) + 2 * ‖a‖) with hA
  set Q : ℝ := Real.pi * Real.exp (2 * zs.length + 2 * ‖a‖) with hQ
  have hA0 : 0 < A := by rw [hA]; positivity
  have hT := FloorSemiring.tendsto_pow_div_factorial_atTop Q
  obtain ⟨m, hm⟩ := (hT.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1 / A))).exists
  have hm' : Q ^ m / ((m.factorial : ℕ) : ℝ) < 1 / A := hm
  have hf : (0:ℝ) < ((m.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [div_lt_div_iff₀ hf hA0] at hm'
  have := hup m
  nlinarith

end NT2


namespace EM
open Complex
open Filter Topology

theorem rpow_tend_zero_x (x : ℝ) (hx : 0 < x) (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun k : ℕ => (x + k) ^ (-σ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (x + k)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hσ).comp h1

theorem tele_real_x (x : ℝ) (hx : 0 < x) (σ : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => (x + k) ^ (-σ) - (x + (k+1:ℕ)) ^ (-σ)) ∧
    ∑' k : ℕ, ((x + k) ^ (-σ) - (x + (k+1:ℕ)) ^ (-σ)) = x ^ (-σ) := by
  have hnn : ∀ k : ℕ, 0 ≤ (x + k) ^ (-σ) - (x + (k+1:ℕ)) ^ (-σ) := by
    intro k
    have : (x + (k+1:ℕ)) ^ (-σ) ≤ (x + k) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    linarith
  have hsum : Summable (fun k : ℕ => (x + k) ^ (-σ) - (x + (k+1:ℕ)) ^ (-σ)) := by
    apply summable_of_sum_range_le hnn (c := x ^ (-σ))
    intro n
    have := Finset.sum_range_sub' (fun k : ℕ => (x + k) ^ (-σ)) n
    rw [this]
    simp only [Nat.cast_zero, add_zero, sub_le_self_iff]
    positivity
  refine ⟨hsum, ?_⟩
  have := tele_tsum (fun k : ℕ => (x + k) ^ (-σ)) 0 hsum (rpow_tend_zero_x x hx σ hσ)
  simpa using this

noncomputable def hTail (x : ℝ) (s : ℂ) : ℂ := ∑' k : ℕ, emD (x + k) s

theorem emD_shift_bound_x (x : ℝ) (hx : 0 < x) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) (k : ℕ) :
    ‖emD (x + k) s‖ ≤ ‖s‖ / s.re * ((x + k) ^ (-s.re) - (x + (k+1:ℕ)) ^ (-s.re)) := by
  have h := emD_bound_tele (x + k) (by positivity) s hs0 hs
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [show x + (k + 1) = x + k + 1 by ring]
  field_simp

theorem hTail_summable (x : ℝ) (hx : 0 < x) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emD (x + k) s) :=
  Summable.of_norm_bounded ((tele_real_x x hx s.re hs0).1.mul_left (‖s‖ / s.re))
    (emD_shift_bound_x x hx s hs0 hs)

theorem hTail_bound (x : ℝ) (hx : 0 < x) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖hTail x s‖ ≤ ‖s‖ * x ^ (-s.re) / s.re := by
  have ht := tele_real_x x hx s.re hs0
  unfold hTail
  refine (norm_tsum_le_tsum_norm (hTail_summable x hx s hs0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum (emD_shift_bound_x x hx s hs0 hs) (hTail_summable x hx s hs0 hs).norm
    (ht.1.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

noncomputable def hMain (x : ℝ) (s : ℂ) : ℂ :=
  ((x:ℝ):ℂ) ^ (-s) + ((x:ℝ):ℂ) ^ (1 - s) / (s - 1) - hTail x s

theorem hurwitz_of_one_lt (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (s : ℂ) (hs : 1 < s.re) :
    HurwitzZeta.hurwitzZeta (x : UnitAddCircle) s = hMain x s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hH := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨hx0.le, hx1⟩ hs
  set f : ℕ → ℂ := fun n => 1 / ((n:ℂ) + (x:ℂ)) ^ s with hf
  have hfs : Summable f := hH.summable
  have hz : HurwitzZeta.hurwitzZeta (x : UnitAddCircle) s = f 0 + ∑' k, f (k + 1) := by
    rw [← hH.tsum_eq]; exact hfs.tsum_eq_zero_add
  set B : ℕ → ℂ := fun k => (((x + k + 1 : ℝ)) : ℂ) ^ (-s) with hB
  have hBf : ∀ k : ℕ, B k = f (k + 1) := by
    intro k
    simp only [hB, hf]
    rw [Complex.cpow_neg]; push_cast; rw [one_div]; ring_nf
  have hBs : Summable B := ((summable_nat_add_iff 1).2 hfs).congr (fun k => (hBf k).symm)
  set g : ℕ → ℂ := fun k => (((x + k : ℝ)) : ℂ) ^ (1 - s) / (s - 1) with hg
  have hD : ∀ k : ℕ, emD (x + k) s = (g k - g (k+1)) - B k := by
    intro k
    simp only [emD, hg, hB]
    push_cast
    rw [sub_div]; ring_nf
  have hDs := hTail_summable x hx0 s hs0 hs1
  have hAs : Summable (fun k => g k - g (k+1)) :=
    (hDs.add hBs).congr (fun k => by rw [hD k]; ring)
  have hgt : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ k : ℕ, ‖g k‖ = (x + k) ^ (-(s.re - 1)) / ‖s - 1‖ := by
      intro k
      simp only [hg]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      congr 2; simp
    simp_rw [e]
    have := (rpow_tend_zero_x x hx0 (s.re - 1) (by linarith)).div_const ‖s - 1‖
    simpa using this
  have hA := tele_tsum g 0 hAs hgt
  have hT : hTail x s = (∑' k, (g k - g (k+1))) - ∑' k, B k := by
    unfold hTail
    rw [← hAs.tsum_sub hBs]
    exact tsum_congr hD
  have hBsum : ∑' k, B k = ∑' k, f (k + 1) := tsum_congr hBf
  unfold hMain
  rw [hT, hA, hBsum, hz]
  have hf0 : f 0 = ((x:ℝ):ℂ) ^ (-s) := by
    simp only [hf]; rw [Complex.cpow_neg]; simp
  rw [hf0]
  simp only [hg, sub_zero]
  push_cast
  simp only [add_zero]
  ring

theorem emD_diffAt (x : ℝ) (hx : 0 < x) (s : ℂ) (hs1 : s ≠ 1) : DifferentiableAt ℂ (emD x) s := by
  have hpos1 : (0:ℝ) < x + 1 := by linarith
  unfold emD
  apply DifferentiableAt.sub
  · refine DifferentiableAt.div ?_ (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hs1)
    · apply DifferentiableAt.sub
      · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
          (Or.inl (by exact_mod_cast hx.ne'))
      · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
          (Or.inl (by exact_mod_cast hpos1.ne'))
  · exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hpos1.ne'))

theorem hTail_diff_ge1 (y : ℝ) (hy : 1 ≤ y) :
    DifferentiableOn ℂ (hTail y) ({s : ℂ | 0 < s.re} \ {1}) := by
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
  have hd : DifferentiableOn ℂ (hTail y) U := by
    apply differentiableOn_tsum_of_summable_norm hsum
    · intro k s hs
      exact (emD_diffAt (y + k) (by positivity) s hs.2).differentiableWithinAt
    · exact hU
    · intro k s hs
      have hsre : δ < s.re := hs.1.1
      have hR : ‖s‖ < R := hs.1.2
      have hpos : (0:ℝ) < y + k := by positivity
      refine (emD_bound_pt (y + k) hpos s (by linarith) hs.2).trans ?_
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have e1 : (y + k) ^ (-(s.re + 1)) ≤ (y + k) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have e2 : (y + k) ^ (-(δ + 1)) ≤ ((k:ℝ) + 1) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hp : 0 ≤ (y + k) ^ (-(s.re + 1)) := by positivity
      calc ‖s‖ * (y + k) ^ (-(s.re + 1)) ≤ R * (y + k) ^ (-(s.re + 1)) := by gcongr
        _ ≤ R * ((k:ℝ) + 1) ^ (-(δ + 1)) := by
          have : 0 ≤ R := le_trans (norm_nonneg _) hR.le
          gcongr; exact e1.trans e2
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

theorem hTail_diff (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    DifferentiableOn ℂ (hTail x) ({s : ℂ | 0 < s.re} \ {1}) := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hsplit : Set.EqOn (fun s => emD x s + hTail (x + 1) s) (hTail x) ({s : ℂ | 0 < s.re} \ {1}) := by
    intro s hs
    show emD x s + hTail (x + 1) s = hTail x s
    unfold hTail
    rw [(hTail_summable x hx0 s hs.1 hs.2).tsum_eq_zero_add]
    congr 1
    · simp
    · exact tsum_congr (fun k => by push_cast; ring_nf)
  refine DifferentiableOn.congr ?_ hsplit.symm
  intro z hz
  exact ((emD_diffAt x hx0 z hz.2).add ((hTail_diff_ge1 (x + 1) (by linarith) z hz).differentiableAt
    (hU.mem_nhds hz))).differentiableWithinAt

/-- Euler–Maclaurin continuation of the Hurwitz zeta function on Re s > 0, s ≠ 1. -/
theorem hurwitz_em (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (x : UnitAddCircle) s = hMain x s := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hx0' : ((x:ℝ):ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hg : AnalyticOnNhd ℂ (hMain x) ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have dA : DifferentiableAt ℂ (fun s : ℂ => ((x:ℝ):ℂ) ^ (-s)) z :=
      differentiableAt_id.neg.const_cpow (Or.inl hx0')
    have dP : DifferentiableAt ℂ (fun s : ℂ => ((x:ℝ):ℂ) ^ (1 - s) / (s - 1)) z :=
      (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hx0')).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hz1)
    have dT : DifferentiableAt ℂ (hTail x) z :=
      (hTail_diff x hx0 hx1 z hz).differentiableAt (hU.mem_nhds hz)
    exact ((dA.add dP).sub dT).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ (HurwitzZeta.hurwitzZeta (x : UnitAddCircle)) ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (HurwitzZeta.differentiableAt_hurwitzZeta _ hz.2).differentiableWithinAt
  have hev : Filter.EventuallyEq (nhds (2:ℂ)) (HurwitzZeta.hurwitzZeta (x : UnitAddCircle)) (hMain x) := by
    have : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
      (Complex.continuous_re.tendsto (2 : ℂ)).eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
    filter_upwards [this] with z hz
    exact hurwitz_of_one_lt x hx0 hx1 z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg halfplane_ne_one_preconnected
    (show (2:ℂ) ∈ ({s : ℂ | 0 < s.re} \ {1}) from ⟨by simp, by norm_num⟩) hev ⟨h0, h1⟩

theorem hurwitz_growth (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    ‖HurwitzZeta.hurwitzZeta (x : UnitAddCircle) s‖ ≤
      x ^ (-s.re) * (1 + 1 / ‖s - 1‖ + ‖s‖ / s.re) := by
  rw [hurwitz_em x hx0 hx1 s h0 h1, hMain]
  have hT := hTail_bound x hx0 s h0 h1
  have hA : ‖((x:ℝ):ℂ) ^ (-s)‖ = x ^ (-s.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]; simp
  have hB : ‖((x:ℝ):ℂ) ^ (1 - s)‖ = x * x ^ (-s.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    rw [show (1 - s).re = 1 + -s.re by simp; ring, Real.rpow_add hx0, Real.rpow_one]
  have hxp : 0 < x ^ (-s.re) := Real.rpow_pos_of_pos hx0 _
  have hs1 : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  have hC : ‖((x:ℝ):ℂ) ^ (1 - s) / (s - 1)‖ ≤ x ^ (-s.re) * (1 / ‖s - 1‖) := by
    rw [norm_div, hB, mul_one_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hs1.le
  calc ‖((x:ℝ):ℂ) ^ (-s) + ((x:ℝ):ℂ) ^ (1 - s) / (s - 1) - hTail x s‖
      ≤ ‖((x:ℝ):ℂ) ^ (-s)‖ + ‖((x:ℝ):ℂ) ^ (1 - s) / (s - 1)‖ + ‖hTail x s‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ x ^ (-s.re) + x ^ (-s.re) * (1 / ‖s - 1‖) + ‖s‖ * x ^ (-s.re) / s.re := by
        rw [hA]; linarith
    _ = x ^ (-s.re) * (1 + 1 / ‖s - 1‖ + ‖s‖ / s.re) := by ring

end EM

open Complex in
/-- Growth of every Dirichlet L-function on Re s > 0, s ≠ 1. -/
theorem L_growth_raw {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) (h0 : 0 < s.re)
    (h1 : s ≠ 1) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ N * (1 + 1 / ‖s - 1‖ + ‖s‖ / s.re) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hN0 : (0:ℝ) < N := by linarith
  set G : ℝ := 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re with hG
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hj : ∀ j : ZMod N, ‖HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s‖ ≤ (N:ℝ) ^ s.re * G := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      rw [map_zero, show (0 : UnitAddCircle) = ((1:ℝ) : UnitAddCircle) from
        (AddCircle.coe_period (p := (1:ℝ))).symm]
      refine (EM.hurwitz_growth 1 one_pos le_rfl s h0 h1).trans ?_
      rw [Real.one_rpow, one_mul]
      exact le_mul_of_one_le_left hG0 (Real.one_le_rpow hN h0.le)
    · rw [ZMod.toAddCircle_apply]
      have hv : 0 < j.val := by
        rcases Nat.eq_zero_or_pos j.val with h | h
        · exact absurd ((ZMod.val_eq_zero j).mp h) hj0
        · exact h
      have hvN : j.val < N := ZMod.val_lt j
      have hx0 : (0:ℝ) < (j.val:ℝ) / N := by positivity
      have hx1 : (j.val:ℝ) / N ≤ 1 := by
        rw [div_le_one hN0]; exact_mod_cast hvN.le
      refine (EM.hurwitz_growth _ hx0 hx1 s h0 h1).trans ?_
      apply mul_le_mul_of_nonneg_right _ hG0
      rw [Real.rpow_neg hx0.le, ← Real.inv_rpow hx0.le]
      apply Real.rpow_le_rpow (by positivity) _ h0.le
      rw [inv_div, div_le_iff₀ (by exact_mod_cast hv)]
      have : (1:ℝ) ≤ j.val := by exact_mod_cast hv
      nlinarith
  show ‖ZMod.LFunction (⇑χ) s‖ ≤ _
  unfold ZMod.LFunction
  rw [norm_mul]
  have hNs : ‖(N:ℂ) ^ (-s)‖ = (N:ℝ) ^ (-s.re) := by
    rw [show (N:ℂ) = ((N:ℝ):ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hN0]; simp
  rw [hNs]
  have hsum : ‖∑ j : ZMod N, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s‖ ≤
      N * ((N:ℝ) ^ s.re * G) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ (Finset.univ : Finset (ZMod N)),
        ‖χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s‖ ≤ (N:ℝ) ^ s.re * G := by
      intro j _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ j)).trans (hj j)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hp : (N:ℝ) ^ (-s.re) * (N:ℝ) ^ s.re = 1 := by
    rw [← Real.rpow_add hN0]; simp
  calc (N:ℝ) ^ (-s.re) * ‖∑ j : ZMod N, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s‖
      ≤ (N:ℝ) ^ (-s.re) * (N * ((N:ℝ) ^ s.re * G)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = N * G := by rw [show (N:ℝ) ^ (-s.re) * (N * ((N:ℝ) ^ s.re * G)) =
          N * G * ((N:ℝ) ^ (-s.re) * (N:ℝ) ^ s.re) by ring, hp, mul_one]


open Complex in
lemma nt_term_split (f : ℕ → ℂ) (σ τ : ℝ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term f ((σ:ℂ) + (τ:ℂ) * Complex.I) n =
      f n * (((n:ℝ) ^ (-σ) : ℝ) : ℂ) * (n:ℂ) ^ (-((τ:ℂ) * Complex.I)) := by
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.cpow_add _ _ hnc]
  push_cast
  rw [Complex.cpow_neg, Complex.cpow_neg]
  field_simp

lemma nt_341_pt (w : ℂ) (hw : ‖w‖ ≤ 1) : 0 ≤ 3 + 4 * w.re + (w ^ 2).re := by
  have h := Complex.sq_norm w
  rw [Complex.normSq_apply] at h
  have h1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  have hre : (w ^ 2).re = w.re * w.re - w.im * w.im := by rw [pow_two, Complex.mul_re]
  rw [hre]
  nlinarith [sq_nonneg (1 + w.re)]

lemma nt_LFunction_logderiv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
      LSeries ((fun n : ℕ => χ (n : ZMod N)) * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have hev : DirichletCharacter.LFunction χ =ᶠ[nhds s] LSeries (fun n : ℕ => χ (n : ZMod N)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  rw [hev.deriv_eq, hev.eq_of_nhds, DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]

/-- The 3-4-1 inequality for a Dirichlet character (ζ in the 3-slot). -/
theorem L_logderiv_341 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 1 < σ)
    (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re
      + 4 * (-deriv (DirichletCharacter.LFunction χ) ((σ:ℂ) + (t:ℂ) * Complex.I) /
          DirichletCharacter.LFunction χ ((σ:ℂ) + (t:ℂ) * Complex.I)).re
      + (-deriv (DirichletCharacter.LFunction (χ ^ 2)) ((σ:ℂ) + ((2 * t : ℝ):ℂ) * Complex.I) /
          DirichletCharacter.LFunction (χ ^ 2) ((σ:ℂ) + ((2 * t : ℝ):ℂ) * Complex.I)).re := by
  set Λ : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) with hΛ
  have h0s : 1 < ((σ:ℂ)).re := by simpa using hσ
  have h1s : 1 < ((σ:ℂ) + (t:ℂ) * Complex.I).re := by simpa using hσ
  have h2s : 1 < ((σ:ℂ) + ((2 * t : ℝ):ℂ) * Complex.I).re := by simpa using hσ
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h0s,
    nt_LFunction_logderiv χ h1s, nt_LFunction_logderiv (χ ^ 2) h2s]
  have S0 := ArithmeticFunction.LSeriesSummable_vonMangoldt h0s
  have S1 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ h1s
  have S2 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ 2) h2s
  unfold LSeries
  rw [Complex.re_tsum S0, Complex.re_tsum S1, Complex.re_tsum S2, ← tsum_mul_left, ← tsum_mul_left]
  have R0 : Summable (fun n => 3 * (LSeries.term Λ (σ:ℂ) n).re) :=
    (S0.mapL Complex.reCLM).mul_left 3
  have R1 : Summable (fun n => 4 * (LSeries.term ((fun n : ℕ => χ (n : ZMod N)) * Λ)
      ((σ:ℂ) + (t:ℂ) * Complex.I) n).re) := (S1.mapL Complex.reCLM).mul_left 4
  have R2 : Summable (fun n => (LSeries.term ((fun n : ℕ => (χ ^ 2) (n : ZMod N)) * Λ)
      ((σ:ℂ) + ((2 * t : ℝ):ℂ) * Complex.I) n).re) := S2.mapL Complex.reCLM
  rw [← R0.tsum_add R1, ← (R0.add R1).tsum_add R2]
  refine tsum_nonneg (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' := hn.ne'
  set v : ℂ := (n:ℂ) ^ (-((t:ℂ) * Complex.I)) with hv
  set u : ℝ := (n:ℝ) ^ (-σ) with hu
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn'
  have hv2 : (n:ℂ) ^ (-(((2 * t : ℝ):ℂ) * Complex.I)) = v ^ 2 := by
    rw [hv, pow_two, ← Complex.cpow_add _ _ hnc]; push_cast; ring_nf
  have hvn : ‖v‖ = 1 := by
    rw [hv, show (n:ℂ) = ((n:ℝ):ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  have t0 : LSeries.term Λ (σ:ℂ) n = Λ n * (u:ℂ) := by
    have := nt_term_split Λ σ 0 n hn'
    simpa using this
  have t1 := nt_term_split ((fun n : ℕ => χ (n : ZMod N)) * Λ) σ t n hn'
  have t2 := nt_term_split ((fun n : ℕ => (χ ^ 2) (n : ZMod N)) * Λ) σ (2 * t) n hn'
  rw [hv2] at t2
  rw [← hv] at t1
  show 0 ≤ 3 * (LSeries.term Λ (σ:ℂ) n).re
    + 4 * (LSeries.term ((fun n : ℕ => χ (n : ZMod N)) * Λ) ((σ:ℂ) + (t:ℂ) * Complex.I) n).re
    + (LSeries.term ((fun n : ℕ => (χ ^ 2) (n : ZMod N)) * Λ) ((σ:ℂ) + ((2 * t : ℝ):ℂ) * Complex.I) n).re
  rw [t0, t1, t2]
  simp only [Pi.mul_apply, MulChar.pow_apply' χ two_ne_zero]
  set w : ℂ := χ n * v with hw
  have hwn : ‖w‖ ≤ 1 := by
    rw [hw, norm_mul, hvn, mul_one]; exact DirichletCharacter.norm_le_one χ _
  have hL : (0:ℝ) ≤ ArithmeticFunction.vonMangoldt n * u :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have e1 : χ n * Λ n * (u:ℂ) * v = ((ArithmeticFunction.vonMangoldt n * u : ℝ) : ℂ) * w := by
    rw [hw, hΛ]; push_cast; ring
  have e2 : χ n ^ 2 * Λ n * (u:ℂ) * v ^ 2 =
      ((ArithmeticFunction.vonMangoldt n * u : ℝ) : ℂ) * w ^ 2 := by
    rw [hw, hΛ]; push_cast; ring
  have e0' : Λ n * (u:ℂ) = ((ArithmeticFunction.vonMangoldt n * u : ℝ) : ℂ) := by
    rw [hΛ]; push_cast; ring
  rw [e1, e2, e0', Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
  have := mul_nonneg hL (nt_341_pt w hwn)
  nlinarith

section NTG
open Complex

/-- Generic Landau core: any entire f with zeta-type growth on Re > 0, a polynomial lower
  bound at 3/2 + iγ, and no zeros on Re ≥ 1. -/
theorem landau_core_generic {f : ℂ → ℂ} (hf : Differentiable ℂ f) {K K' : ℝ} (hK : 1 ≤ K)
    (hK' : 1 ≤ K')
    (hgr : ∀ w : ℂ, 0 < w.re → w ≠ 1 → ‖f w‖ ≤ K * (1 + 1 / ‖w - 1‖ + ‖w‖ / w.re))
    (hlow : ∀ γ : ℝ, 2 ≤ |γ| → 1 / (K' * |γ|) ≤ ‖f ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖)
    (hnz : ∀ w : ℂ, 1 ≤ w.re → f w ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv f ((σ:ℂ) + (γ:ℂ) * Complex.I) / f ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ C * Real.log |γ| ∧
      ∀ β : ℝ, |3/2 - β| ≤ 11/20 → β < σ → f ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
        (-deriv f ((σ:ℂ) + (γ:ℂ) * Complex.I) / f ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
          ≤ C * Real.log |γ| - 1 / (σ - β) := by
  set A : ℝ := 10 * K * K' with hA
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA1
  refine ⟨1760 * (2 * Real.log A + 4), by positivity, ?_⟩
  intro γ hγ σ hσ1 hσ2
  set s0 : ℂ := (3/2:ℂ) + (γ:ℂ) * Complex.I with hs0
  set z : ℂ := (σ:ℂ) + (γ:ℂ) * Complex.I with hz
  have hγ0 : 0 < |γ| := by linarith
  have hγne : |γ| ≠ 0 := hγ0.ne'
  have hK'0 : K' ≠ 0 := by linarith
  have hl2 : 1/2 ≤ Real.log |γ| := by
    have := Real.log_le_log (by norm_num) hγ
    have := Real.log_two_gt_d9; linarith
  set M : ℝ := Real.log (A * |γ| ^ 2) with hM
  have hM0 : 0 ≤ M := Real.log_nonneg (by nlinarith)
  have hMle : M + 1 ≤ (2 * Real.log A + 4) * Real.log |γ| := by
    rw [hM, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast
    nlinarith [mul_nonneg hlA (by linarith : (0:ℝ) ≤ Real.log |γ| - 1/2)]
  have hfs0 : f s0 ≠ 0 := hnz s0 (by simp [hs0]; norm_num)
  have hlow0 := hlow γ hγ
  have hb : ∀ w ∈ Metric.closedBall s0 (6/5), ‖f w‖ ≤ Real.exp M * ‖f s0‖ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [hM, Real.exp_log (by positivity)]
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
    have hw1 : w ≠ 1 := by intro h; rw [h] at hwim; simp at hwim; linarith
    have hnw : ‖w‖ ≤ |γ| + 3 := by
      have h1 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
        have := norm_add_le s0 (w - s0); simpa using this
      have h2 : ‖s0‖ ≤ 3/2 + |γ| := by
        rw [hs0]; refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num
      linarith
    have hwm1 : 4/5 ≤ ‖w - 1‖ := by
      have := Complex.abs_im_le_norm (w - 1); simp at this; linarith
    have hfw := hgr w (by linarith) hw1
    have a : 1 / ‖w - 1‖ ≤ 5/4 := by rw [div_le_iff₀ (by linarith)]; linarith
    have b : ‖w‖ / w.re ≤ 10/3 * (|γ| + 3) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ ‖w‖ := norm_nonneg _
      nlinarith
    have hfw2 : ‖f w‖ ≤ K * (10 * |γ|) := by
      refine hfw.trans (mul_le_mul_of_nonneg_left ?_ (by linarith)); linarith
    have e : K * (10 * |γ|) = A * |γ| ^ 2 * (1 / (K' * |γ|)) := by
      rw [hA]; field_simp
    calc ‖f w‖ ≤ K * (10 * |γ|) := hfw2
      _ = A * |γ| ^ 2 * (1 / (K' * |γ|)) := e
      _ ≤ A * |γ| ^ 2 * ‖f s0‖ := mul_le_mul_of_nonneg_left hlow0 (by positivity)
  have hzs : z - s0 = ((σ - 3/2 : ℝ) : ℂ) := by rw [hz, hs0]; push_cast; ring
  have hzd : ‖z - s0‖ ≤ 1/2 := by
    rw [hzs, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzre : z.re = σ := by simp [hz]
  have hzeros : ∀ w ∈ Metric.closedBall s0 (11/20), f w = 0 → w.re < z.re := by
    intro w _ hw0
    rw [hzre]
    by_contra hc
    exact hnz w (by linarith [not_lt.mp hc]) hw0
  obtain ⟨hA', hB'⟩ := landau_entire (r1 := 1/2) (r2 := 11/20) (R := 6/5) (by norm_num)
    (by norm_num) (by norm_num) hf hfs0 hM0 hb hzd hzeros
  have hconst : (8 * (M + 1) * (11/20) / (11/20 - 1/2) ^ 2 : ℝ) = 1760 * (M + 1) := by
    norm_num; ring
  rw [hconst] at hA' hB'
  have hKM : 1760 * (M + 1) ≤ 1760 * (2 * Real.log A + 4) * Real.log |γ| := by nlinarith
  refine ⟨by linarith, ?_⟩
  intro β hβ hβσ hβz
  set ρ : ℂ := (β:ℂ) + (γ:ℂ) * Complex.I with hρ
  have hρs : ρ - s0 = ((β - 3/2 : ℝ) : ℂ) := by rw [hρ, hs0]; push_cast; ring
  have hρm : ρ ∈ Metric.closedBall s0 (11/20) := by
    rw [Metric.mem_closedBall, dist_eq_norm, hρs, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm]
    exact hβ
  have hb' := hB' ρ hρm hβz
  have hzr : z - ρ = ((σ - β : ℝ) : ℂ) := by rw [hz, hρ]; push_cast; ring
  have hre1 : (1 / (z - ρ)).re = 1 / (σ - β) := by
    rw [hzr, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre1] at hb'
  linarith

/-- Generic de la Vallée-Poussin assembly: ζ in the 3-slot, any B in the 4-slot, any Cf in the 1-slot. -/
theorem dvp_generic {B Cf : ℂ → ℂ}
    (h341 : ∀ σ : ℝ, 1 < σ → ∀ t : ℝ,
      0 ≤ 3 * (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re
        + 4 * (-deriv B ((σ:ℂ) + (t:ℂ) * Complex.I) / B ((σ:ℂ) + (t:ℂ) * Complex.I)).re
        + (-deriv Cf ((σ:ℂ) + ((2 * t : ℝ):ℂ) * Complex.I) /
            Cf ((σ:ℂ) + ((2 * t : ℝ):ℂ) * Complex.I)).re)
    (H3 : ∃ C : ℝ, ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ β : ℝ, 1 < σ → σ ≤ 2 → β < σ →
      B ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
      (-deriv B ((σ:ℂ) + (γ:ℂ) * Complex.I) / B ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ C * Real.log |γ| - 1 / (σ - β))
    (H3b : ∃ C : ℝ, ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv Cf ((σ:ℂ) + (γ:ℂ) * Complex.I) / Cf ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ C * Real.log |γ|)
    (hnz : ∀ w : ℂ, 1 ≤ w.re → B w ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      B ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  obtain ⟨C1, h1⟩ := zetaHyp1_proof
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
  · exact hnz ((β:ℂ) + (t:ℂ) * Complex.I) (by simpa using hb1) hz
  have hb1' : β < 1 := lt_of_not_ge hb1
  set a : ℝ := 1 / (2 * K * L) with ha
  have hapos : 0 < a := by positivity
  have hKL : 0 < K * L := by positivity
  have hσ1 : 1 < 1 + a := by linarith
  have hale : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]; nlinarith
  set σ : ℝ := 1 + a with hσ
  have hσ2 : σ ≤ 2 := by linarith
  have hβσ : β < σ := by linarith
  have e3 := h341 σ (by linarith) t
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
          mul_le_mul_of_nonneg_right (le_abs_self C4)
            (by linarith [Real.log_nonneg (show (1:ℝ) ≤ |2*t| by linarith)])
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

theorem hyp3_of_core {f : ℂ → ℂ}
    (hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv f ((σ:ℂ) + (γ:ℂ) * Complex.I) / f ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ C * Real.log |γ| ∧
      ∀ β : ℝ, |3/2 - β| ≤ 11/20 → β < σ → f ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
        (-deriv f ((σ:ℂ) + (γ:ℂ) * Complex.I) / f ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
          ≤ C * Real.log |γ| - 1 / (σ - β)) :
    ∃ C : ℝ, ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ β : ℝ, 1 < σ → σ ≤ 2 → β < σ →
      f ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
      (-deriv f ((σ:ℂ) + (γ:ℂ) * Complex.I) / f ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ C * Real.log |γ| - 1 / (σ - β) := by
  obtain ⟨C, hC0, hC⟩ := hC
  refine ⟨C + 40, fun γ hγ σ β h1 h2 hβσ hβz => ?_⟩
  have hl2 : 1/2 ≤ Real.log |γ| := by
    have := Real.log_le_log (by norm_num) hγ
    have := Real.log_two_gt_d9; linarith
  obtain ⟨hA, hB⟩ := hC γ hγ σ h1 h2
  by_cases hβ : |3/2 - β| ≤ 11/20
  · have := hB β hβ hβσ hβz
    have : 0 ≤ 40 * Real.log |γ| := by linarith
    nlinarith
  · have hβ' : β < 19/20 := by
      by_contra hc
      exact hβ (abs_le.mpr ⟨by linarith [not_lt.mp hc], by linarith⟩)
    have hpos : 0 < σ - β := by linarith
    have hinv : 1 / (σ - β) ≤ 20 := by
      rw [div_le_iff₀ hpos]; linarith
    nlinarith

lemma L_lower {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (γ : ℝ) (hγ : 2 ≤ |γ|) :
    1 / ((192 * (N:ℝ) ^ 4) * |γ|) ≤
      ‖DirichletCharacter.LFunction χ ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖ := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hγ0 : 0 < |γ| := by linarith
  have hp := DirichletCharacter.norm_LFunction_product_ge_one χ (x := 1/2) (by norm_num) γ
  have e1 : (1:ℂ) + ((1/2:ℝ):ℂ) = (3/2:ℂ) := by push_cast; norm_num
  have e2 : (3/2:ℂ) + Complex.I * (γ:ℂ) = (3/2:ℂ) + (γ:ℂ) * Complex.I := by ring
  have e3 : (3/2:ℂ) + 2 * Complex.I * (γ:ℂ) =
      (3/2:ℂ) + (((2 * γ : ℝ)) : ℂ) * Complex.I := by push_cast; ring
  rw [e1, e2, e3, norm_mul, norm_mul, norm_pow, norm_pow] at hp
  set u1 := ‖DirichletCharacter.LFunctionTrivChar N (3/2:ℂ)‖ with hu1
  set ℓ := ‖DirichletCharacter.LFunction χ ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖ with hℓ
  set u2 := ‖DirichletCharacter.LFunction (χ ^ 2) ((3/2:ℂ) + (((2 * γ : ℝ)) : ℂ) * Complex.I)‖
    with hu2
  have hu1b : u1 ≤ 4 * N := by
    have := L_growth_raw (1 : DirichletCharacter ℂ N) (3/2:ℂ) (by norm_num) (by norm_num)
    have n1 : ‖(3/2:ℂ) - 1‖ = 1/2 := by
      rw [show (3/2:ℂ) - 1 = ((1/2:ℝ):ℂ) by push_cast; norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have n2 : ‖(3/2:ℂ)‖ = 3/2 := by
      rw [show (3/2:ℂ) = ((3/2:ℝ):ℂ) by push_cast; norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have n3 : (3/2:ℂ).re = 3/2 := by norm_num
    rw [n1, n2, n3] at this
    rw [hu1]; linarith
  have hu2b : u2 ≤ 3 * N * |γ| := by
    set w : ℂ := (3/2:ℂ) + (((2 * γ : ℝ)) : ℂ) * Complex.I with hw
    have hwre : w.re = 3/2 := by simp [hw]
    have hw1 : w ≠ 1 := by
      intro h; have := congrArg Complex.re h; rw [hwre] at this; norm_num at this
    have := L_growth_raw (χ ^ 2) w (by rw [hwre]; norm_num) hw1
    have hwm1 : 2 * |γ| ≤ ‖w - 1‖ := by
      have h1 := Complex.abs_im_le_norm (w - 1)
      have him : (w - 1).im = 2 * γ := by rw [hw]; simp
      rw [him, abs_mul, abs_two] at h1; exact h1
    have hnw : ‖w‖ ≤ 3/2 + 2 * |γ| := by
      rw [hw]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      norm_num
    have a : 1 / ‖w - 1‖ ≤ 1/4 := by rw [div_le_iff₀ (by linarith)]; linarith
    have b : ‖w‖ / w.re ≤ 1 + 4/3 * |γ| := by
      rw [hwre, div_le_iff₀ (by norm_num)]; linarith
    have hNn : (0:ℝ) ≤ N := by linarith
    rw [hu2]
    calc ‖DirichletCharacter.LFunction (χ ^ 2) w‖ ≤ N * (1 + 1 / ‖w - 1‖ + ‖w‖ / w.re) := this
      _ ≤ N * (1 + 1/4 + (1 + 4/3 * |γ|)) := by
          apply mul_le_mul_of_nonneg_left _ hNn; linarith
      _ ≤ 3 * N * |γ| := by nlinarith
  have hu1n : 0 ≤ u1 := norm_nonneg _
  have hu2n : 0 ≤ u2 := norm_nonneg _
  have hℓn : 0 ≤ ℓ := norm_nonneg _
  have hX : 1 ≤ (192 * (N:ℝ) ^ 4) * |γ| := by
    have : (1:ℝ) ≤ (N:ℝ) ^ 4 := one_le_pow₀ hN
    nlinarith
  have h4 : 1 ≤ ((192 * (N:ℝ) ^ 4) * |γ|) * ℓ ^ 4 := by
    have hp' : 1 ≤ u1 ^ 3 * ℓ ^ 4 * u2 := hp
    have a1 : u1 ^ 3 ≤ (4 * N) ^ 3 := pow_le_pow_left₀ hu1n hu1b 3
    have a2 : u1 ^ 3 * ℓ ^ 4 * u2 ≤ (4 * N) ^ 3 * ℓ ^ 4 * (3 * N * |γ|) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right a1 (by positivity)) hu2b hu2n (by positivity)
    nlinarith
  by_cases hl1 : 1 ≤ ℓ
  · calc 1 / ((192 * (N:ℝ) ^ 4) * |γ|) ≤ 1 := by rw [div_le_one (by linarith)]; exact hX
      _ ≤ ℓ := hl1
  · have hl1' : ℓ < 1 := lt_of_not_ge hl1
    have hl4 : ℓ ^ 4 ≤ ℓ := by
      have : ℓ ^ 4 = ℓ * ℓ ^ 3 := by ring
      rw [this]
      exact mul_le_of_le_one_right hℓn (pow_le_one₀ hℓn hl1'.le)
    rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- de la Vallée-Poussin zero-free region for L(s,χ), χ² ≠ 1, at |t| ≥ 2. -/
theorem nt_gen_1 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ^ 2 ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      DirichletCharacter.LFunction χ ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hχ1 : χ ≠ 1 := by rintro rfl; exact hχ (one_pow 2)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hK' : (1:ℝ) ≤ 192 * (N:ℝ) ^ 4 := by
    have : (1:ℝ) ≤ (N:ℝ) ^ 4 := one_le_pow₀ hN
    linarith
  have coreB := landau_core_generic (f := DirichletCharacter.LFunction χ)
    (DirichletCharacter.differentiable_LFunction hχ1) hN hK'
    (fun w h0 h1 => L_growth_raw χ w h0 h1) (fun γ hγ => L_lower χ γ hγ)
    (fun w hw => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hw)
  have coreC := landau_core_generic (f := DirichletCharacter.LFunction (χ ^ 2))
    (DirichletCharacter.differentiable_LFunction hχ) hN hK'
    (fun w h0 h1 => L_growth_raw (χ ^ 2) w h0 h1) (fun γ hγ => L_lower (χ ^ 2) γ hγ)
    (fun w hw => DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ ^ 2) (Or.inl hχ) hw)
  obtain ⟨C, _, hC⟩ := coreC
  exact dvp_generic (fun σ hσ t => L_logderiv_341 χ hσ t) (hyp3_of_core coreB)
    ⟨C, fun γ hγ σ h1 h2 => (hC γ hγ σ h1 h2).1⟩
    (fun w hw => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hw)


theorem landau_core_generic_explicit {f : ℂ → ℂ} (hf : Differentiable ℂ f) {K K' : ℝ} (hK : 1 ≤ K)
    (hK' : 1 ≤ K')
    (hgr : ∀ w : ℂ, 0 < w.re → w ≠ 1 → ‖f w‖ ≤ K * (1 + 1 / ‖w - 1‖ + ‖w‖ / w.re))
    (hlow : ∀ γ : ℝ, 2 ≤ |γ| → 1 / (K' * |γ|) ≤ ‖f ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖)
    (hnz : ∀ w : ℂ, 1 ≤ w.re → f w ≠ 0) :
    ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv f ((σ:ℂ) + (γ:ℂ) * Complex.I) / f ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ (1760 * (2 * Real.log (10 * K * K') + 4)) * Real.log |γ| ∧
      ∀ β : ℝ, |3/2 - β| ≤ 11/20 → β < σ → f ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
        (-deriv f ((σ:ℂ) + (γ:ℂ) * Complex.I) / f ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
          ≤ (1760 * (2 * Real.log (10 * K * K') + 4)) * Real.log |γ| - 1 / (σ - β) := by
  set A : ℝ := 10 * K * K' with hA
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA1
  intro γ hγ σ hσ1 hσ2
  set s0 : ℂ := (3/2:ℂ) + (γ:ℂ) * Complex.I with hs0
  set z : ℂ := (σ:ℂ) + (γ:ℂ) * Complex.I with hz
  have hγ0 : 0 < |γ| := by linarith
  have hγne : |γ| ≠ 0 := hγ0.ne'
  have hK'0 : K' ≠ 0 := by linarith
  have hl2 : 1/2 ≤ Real.log |γ| := by
    have := Real.log_le_log (by norm_num) hγ
    have := Real.log_two_gt_d9; linarith
  set M : ℝ := Real.log (A * |γ| ^ 2) with hM
  have hM0 : 0 ≤ M := Real.log_nonneg (by nlinarith)
  have hMle : M + 1 ≤ (2 * Real.log A + 4) * Real.log |γ| := by
    rw [hM, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast
    nlinarith [mul_nonneg hlA (by linarith : (0:ℝ) ≤ Real.log |γ| - 1/2)]
  have hfs0 : f s0 ≠ 0 := hnz s0 (by simp [hs0]; norm_num)
  have hlow0 := hlow γ hγ
  have hb : ∀ w ∈ Metric.closedBall s0 (6/5), ‖f w‖ ≤ Real.exp M * ‖f s0‖ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [hM, Real.exp_log (by positivity)]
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
    have hw1 : w ≠ 1 := by intro h; rw [h] at hwim; simp at hwim; linarith
    have hnw : ‖w‖ ≤ |γ| + 3 := by
      have h1 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
        have := norm_add_le s0 (w - s0); simpa using this
      have h2 : ‖s0‖ ≤ 3/2 + |γ| := by
        rw [hs0]; refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num
      linarith
    have hwm1 : 4/5 ≤ ‖w - 1‖ := by
      have := Complex.abs_im_le_norm (w - 1); simp at this; linarith
    have hfw := hgr w (by linarith) hw1
    have a : 1 / ‖w - 1‖ ≤ 5/4 := by rw [div_le_iff₀ (by linarith)]; linarith
    have b : ‖w‖ / w.re ≤ 10/3 * (|γ| + 3) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ ‖w‖ := norm_nonneg _
      nlinarith
    have hfw2 : ‖f w‖ ≤ K * (10 * |γ|) := by
      refine hfw.trans (mul_le_mul_of_nonneg_left ?_ (by linarith)); linarith
    have e : K * (10 * |γ|) = A * |γ| ^ 2 * (1 / (K' * |γ|)) := by
      rw [hA]; field_simp
    calc ‖f w‖ ≤ K * (10 * |γ|) := hfw2
      _ = A * |γ| ^ 2 * (1 / (K' * |γ|)) := e
      _ ≤ A * |γ| ^ 2 * ‖f s0‖ := mul_le_mul_of_nonneg_left hlow0 (by positivity)
  have hzs : z - s0 = ((σ - 3/2 : ℝ) : ℂ) := by rw [hz, hs0]; push_cast; ring
  have hzd : ‖z - s0‖ ≤ 1/2 := by
    rw [hzs, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzre : z.re = σ := by simp [hz]
  have hzeros : ∀ w ∈ Metric.closedBall s0 (11/20), f w = 0 → w.re < z.re := by
    intro w _ hw0
    rw [hzre]
    by_contra hc
    exact hnz w (by linarith [not_lt.mp hc]) hw0
  obtain ⟨hA', hB'⟩ := landau_entire (r1 := 1/2) (r2 := 11/20) (R := 6/5) (by norm_num)
    (by norm_num) (by norm_num) hf hfs0 hM0 hb hzd hzeros
  have hconst : (8 * (M + 1) * (11/20) / (11/20 - 1/2) ^ 2 : ℝ) = 1760 * (M + 1) := by
    norm_num; ring
  rw [hconst] at hA' hB'
  have hKM : 1760 * (M + 1) ≤ 1760 * (2 * Real.log A + 4) * Real.log |γ| := by nlinarith
  refine ⟨by linarith, ?_⟩
  intro β hβ hβσ hβz
  set ρ : ℂ := (β:ℂ) + (γ:ℂ) * Complex.I with hρ
  have hρs : ρ - s0 = ((β - 3/2 : ℝ) : ℂ) := by rw [hρ, hs0]; push_cast; ring
  have hρm : ρ ∈ Metric.closedBall s0 (11/20) := by
    rw [Metric.mem_closedBall, dist_eq_norm, hρs, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm]
    exact hβ
  have hb' := hB' ρ hρm hβz
  have hzr : z - ρ = ((σ - β : ℝ) : ℂ) := by rw [hz, hρ]; push_cast; ring
  have hre1 : (1 / (z - ρ)).re = 1 / (σ - β) := by
    rw [hzr, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre1] at hb'
  linarith


theorem dvp_explicit_of {B Cf : ℂ → ℂ} (C1 C3 C4 : ℝ)
    (h341 : ∀ σ : ℝ, 1 < σ → ∀ t : ℝ,
      0 ≤ 3 * (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re
        + 4 * (-deriv B ((σ:ℂ) + (t:ℂ) * Complex.I) / B ((σ:ℂ) + (t:ℂ) * Complex.I)).re
        + (-deriv Cf ((σ:ℂ) + ((2 * t : ℝ):ℂ) * Complex.I) /
            Cf ((σ:ℂ) + ((2 * t : ℝ):ℂ) * Complex.I)).re)
    (h1 : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re ≤ 1 / (σ - 1) + C1)
    (h3 : ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ β : ℝ, 1 < σ → σ ≤ 2 → β < σ →
      B ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
      (-deriv B ((σ:ℂ) + (γ:ℂ) * Complex.I) / B ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ C3 * Real.log |γ| - 1 / (σ - β))
    (h4 : ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv Cf ((σ:ℂ) + (γ:ℂ) * Complex.I) / Cf ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ C4 * Real.log |γ|)
    (hnz : ∀ w : ℂ, 1 ≤ w.re → B w ≠ 0) :
    ∀ σ t : ℝ, 2 ≤ |t| → 1 - (1 / (14 * (6 * |C1| + 4 * |C3| + 2 * |C4| + 1))) / Real.log |t| < σ →
      B ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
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
  · exact hnz ((β:ℂ) + (t:ℂ) * Complex.I) (by simpa using hb1) hz
  have hb1' : β < 1 := lt_of_not_ge hb1
  set a : ℝ := 1 / (2 * K * L) with ha
  have hapos : 0 < a := by positivity
  have hKL : 0 < K * L := by positivity
  have hσ1 : 1 < 1 + a := by linarith
  have hale : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]; nlinarith
  set σ : ℝ := 1 + a with hσ
  have hσ2 : σ ≤ 2 := by linarith
  have hβσ : β < σ := by linarith
  have e3 := h341 σ (by linarith) t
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
          mul_le_mul_of_nonneg_right (le_abs_self C4)
            (by linarith [Real.log_nonneg (show (1:ℝ) ≤ |2*t| by linarith)])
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

theorem hyp3_of_core_explicit {f : ℂ → ℂ} (C : ℝ)
    (hC : ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv f ((σ:ℂ) + (γ:ℂ) * Complex.I) / f ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ C * Real.log |γ| ∧
      ∀ β : ℝ, |3/2 - β| ≤ 11/20 → β < σ → f ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
        (-deriv f ((σ:ℂ) + (γ:ℂ) * Complex.I) / f ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
          ≤ C * Real.log |γ| - 1 / (σ - β)) (hC0 : 0 ≤ C) :
    ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ β : ℝ, 1 < σ → σ ≤ 2 → β < σ →
      f ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
      (-deriv f ((σ:ℂ) + (γ:ℂ) * Complex.I) / f ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ (C + 40) * Real.log |γ| - 1 / (σ - β) := by
  intro γ hγ σ β h1 h2 hβσ hβz
  have hl2 : 1/2 ≤ Real.log |γ| := by
    have := Real.log_le_log (by norm_num) hγ
    have := Real.log_two_gt_d9; linarith
  obtain ⟨hA, hB⟩ := hC γ hγ σ h1 h2
  by_cases hβ : |3/2 - β| ≤ 11/20
  · have := hB β hβ hβσ hβz
    have : 0 ≤ 40 * Real.log |γ| := by linarith
    nlinarith
  · have hβ' : β < 19/20 := by
      by_contra hc
      exact hβ (abs_le.mpr ⟨by linarith [not_lt.mp hc], by linarith⟩)
    have hpos : 0 < σ - β := by linarith
    have hinv : 1 / (σ - β) ≤ 20 := by
      rw [div_le_iff₀ hpos]; linarith
    nlinarith

theorem landau_core_generic_grow {f : ℂ → ℂ} (hf : Differentiable ℂ f) {K K' : ℝ} (hK : 1 ≤ K)
    (hK' : 1 ≤ K')
    (hgr : ∀ w : ℂ, 0 < w.re → w ≠ 1 → ‖f w‖ ≤ K * (1 + 1 / ‖w - 1‖ + ‖w‖ / w.re))
    (hlow : ∀ γ : ℝ, 2 ≤ |γ| → 1 / (K' * |γ|) ≤ ‖f ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖)
    (hnz : ∀ w : ℂ, 1 ≤ w.re → f w ≠ 0) :
    ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv f ((σ:ℂ) + (γ:ℂ) * Complex.I) / f ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ (140 * (2 * Real.log (52 * K * K') + 4)) * Real.log |γ| ∧
      ∀ β : ℝ, |3/2 - β| ≤ 7/10 → β < σ → f ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
        (-deriv f ((σ:ℂ) + (γ:ℂ) * Complex.I) / f ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
          ≤ (140 * (2 * Real.log (52 * K * K') + 4)) * Real.log |γ| - 1 / (σ - β) := by
  set A : ℝ := 52 * K * K' with hA
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA1
  intro γ hγ σ hσ1 hσ2
  set s0 : ℂ := (3/2:ℂ) + (γ:ℂ) * Complex.I with hs0
  set z : ℂ := (σ:ℂ) + (γ:ℂ) * Complex.I with hz
  have hγ0 : 0 < |γ| := by linarith
  have hγne : |γ| ≠ 0 := hγ0.ne'
  have hK'0 : K' ≠ 0 := by linarith
  have hl2 : 1/2 ≤ Real.log |γ| := by
    have := Real.log_le_log (by norm_num) hγ
    have := Real.log_two_gt_d9; linarith
  set M : ℝ := Real.log (A * |γ| ^ 2) with hM
  have hM0 : 0 ≤ M := Real.log_nonneg (by nlinarith)
  have hMle : M + 1 ≤ (2 * Real.log A + 4) * Real.log |γ| := by
    rw [hM, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast
    nlinarith [mul_nonneg hlA (by linarith : (0:ℝ) ≤ Real.log |γ| - 1/2)]
  have hfs0 : f s0 ≠ 0 := hnz s0 (by simp [hs0]; norm_num)
  have hlow0 := hlow γ hγ
  have hb : ∀ w ∈ Metric.closedBall s0 (29/20), ‖f w‖ ≤ Real.exp M * ‖f s0‖ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [hM, Real.exp_log (by positivity)]
    have hre := Complex.abs_re_le_norm (w - s0)
    have him := Complex.abs_im_le_norm (w - s0)
    have hre' : (w - s0).re = w.re - 3/2 := by simp [hs0]
    have him' : (w - s0).im = w.im - γ := by simp [hs0]
    rw [hre'] at hre; rw [him'] at him
    have hwre1 : 1/20 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
    have hwim : 11/20 ≤ |w.im| := by
      have h1 : |γ| ≤ |w.im| + |w.im - γ| := by
        have := abs_sub_abs_le_abs_sub γ w.im
        rw [abs_sub_comm γ w.im] at this; linarith
      linarith
    have hw1 : w ≠ 1 := by intro h; rw [h] at hwim; simp at hwim; linarith
    have hnw : ‖w‖ ≤ |γ| + 3 := by
      have h1 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
        have := norm_add_le s0 (w - s0); simpa using this
      have h2 : ‖s0‖ ≤ 3/2 + |γ| := by
        rw [hs0]; refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num
      linarith
    have hwm1 : 11/20 ≤ ‖w - 1‖ := by
      have := Complex.abs_im_le_norm (w - 1); simp at this; linarith
    have hfw := hgr w (by linarith) hw1
    have a : 1 / ‖w - 1‖ ≤ 20/11 := by rw [div_le_iff₀ (by linarith)]; linarith
    have b : ‖w‖ / w.re ≤ 20 * (|γ| + 3) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ ‖w‖ := norm_nonneg _
      nlinarith
    have hfw2 : ‖f w‖ ≤ K * (52 * |γ|) := by
      refine hfw.trans (mul_le_mul_of_nonneg_left ?_ (by linarith)); linarith
    have e : K * (52 * |γ|) = A * |γ| ^ 2 * (1 / (K' * |γ|)) := by
      rw [hA]; field_simp
    calc ‖f w‖ ≤ K * (52 * |γ|) := hfw2
      _ = A * |γ| ^ 2 * (1 / (K' * |γ|)) := e
      _ ≤ A * |γ| ^ 2 * ‖f s0‖ := mul_le_mul_of_nonneg_left hlow0 (by positivity)
  have hzs : z - s0 = ((σ - 3/2 : ℝ) : ℂ) := by rw [hz, hs0]; push_cast; ring
  have hzd : ‖z - s0‖ ≤ 1/2 := by
    rw [hzs, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzre : z.re = σ := by simp [hz]
  have hzeros : ∀ w ∈ Metric.closedBall s0 (7/10), f w = 0 → w.re < z.re := by
    intro w _ hw0
    rw [hzre]
    by_contra hc
    exact hnz w (by linarith [not_lt.mp hc]) hw0
  obtain ⟨hA', hB'⟩ := landau_entire (r1 := 1/2) (r2 := 7/10) (R := 29/20) (by norm_num)
    (by norm_num) (by norm_num) hf hfs0 hM0 hb hzd hzeros
  have hconst : (8 * (M + 1) * (7/10) / (7/10 - 1/2) ^ 2 : ℝ) = 140 * (M + 1) := by
    norm_num; ring
  rw [hconst] at hA' hB'
  have hKM : 140 * (M + 1) ≤ 140 * (2 * Real.log A + 4) * Real.log |γ| := by nlinarith
  refine ⟨by linarith, ?_⟩
  intro β hβ hβσ hβz
  set ρ : ℂ := (β:ℂ) + (γ:ℂ) * Complex.I with hρ
  have hρs : ρ - s0 = ((β - 3/2 : ℝ) : ℂ) := by rw [hρ, hs0]; push_cast; ring
  have hρm : ρ ∈ Metric.closedBall s0 (7/10) := by
    rw [Metric.mem_closedBall, dist_eq_norm, hρs, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm]
    exact hβ
  have hb' := hB' ρ hρm hβz
  have hzr : z - ρ = ((σ - β : ℝ) : ℂ) := by rw [hz, hρ]; push_cast; ring
  have hre1 : (1 / (z - ρ)).re = 1 / (σ - β) := by
    rw [hzr, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre1] at hb'
  linarith

theorem hyp3_of_core_grow {f : ℂ → ℂ} (C : ℝ)
    (hC : ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv f ((σ:ℂ) + (γ:ℂ) * Complex.I) / f ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ C * Real.log |γ| ∧
      ∀ β : ℝ, |3/2 - β| ≤ 7/10 → β < σ → f ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
        (-deriv f ((σ:ℂ) + (γ:ℂ) * Complex.I) / f ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
          ≤ C * Real.log |γ| - 1 / (σ - β)) (hC0 : 0 ≤ C) :
    ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ β : ℝ, 1 < σ → σ ≤ 2 → β < σ →
      f ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
      (-deriv f ((σ:ℂ) + (γ:ℂ) * Complex.I) / f ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ (C + 10) * Real.log |γ| - 1 / (σ - β) := by
  intro γ hγ σ β h1 h2 hβσ hβz
  have hl2 : 1/2 ≤ Real.log |γ| := by
    have := Real.log_le_log (by norm_num) hγ
    have := Real.log_two_gt_d9; linarith
  obtain ⟨hA, hB⟩ := hC γ hγ σ h1 h2
  by_cases hβ : |3/2 - β| ≤ 7/10
  · have := hB β hβ hβσ hβz
    have : 0 ≤ 10 * Real.log |γ| := by linarith
    nlinarith
  · have hβ' : β < 4/5 := by
      by_contra hc
      exact hβ (abs_le.mpr ⟨by linarith [not_lt.mp hc], by linarith⟩)
    have hpos : 0 < σ - β := by linarith
    have hinv : 1 / (σ - β) ≤ 5 := by
      rw [div_le_iff₀ hpos]; linarith
    nlinarith

end NTG

#print axioms landau_core_generic
#print axioms dvp_generic
#print axioms L_lower
#print axioms nt_gen_1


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

/-- EXPLICIT de la Vallée-Poussin zero-free region for L(s,χ), χ² ≠ 1, modulus N, |t| ≥ 2. -/
theorem nt_gen_1_explicit {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ^ 2 ≠ 1) :
    ∀ σ t : ℝ, 2 ≤ |t| →
      1 - (1 / (14 * (6 * (1760 * (Real.log 40 + 1))
        + 6 * (1760 * (2 * Real.log (10 * (N:ℝ) * (192 * (N:ℝ) ^ 4)) + 4)) + 161))) / Real.log |t| < σ →
      DirichletCharacter.LFunction χ ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hχ1 : χ ≠ 1 := by rintro rfl; exact hχ (one_pow 2)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hK' : (1:ℝ) ≤ 192 * (N:ℝ) ^ 4 := by
    have : (1:ℝ) ≤ (N:ℝ) ^ 4 := one_le_pow₀ hN
    linarith
  set C : ℝ := 1760 * (2 * Real.log (10 * (N:ℝ) * (192 * (N:ℝ) ^ 4)) + 4) with hCdef
  have hC0 : 0 ≤ C := by
    have : 0 ≤ Real.log (10 * (N:ℝ) * (192 * (N:ℝ) ^ 4)) := Real.log_nonneg (by nlinarith)
    rw [hCdef]; positivity
  have coreB := landau_core_generic_explicit (f := DirichletCharacter.LFunction χ)
    (DirichletCharacter.differentiable_LFunction hχ1) hN hK'
    (fun w h0 h1 => L_growth_raw χ w h0 h1) (fun γ hγ => L_lower χ γ hγ)
    (fun w hw => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hw)
  have coreC := landau_core_generic_explicit (f := DirichletCharacter.LFunction (χ ^ 2))
    (DirichletCharacter.differentiable_LFunction hχ) hN hK'
    (fun w h0 h1 => L_growth_raw (χ ^ 2) w h0 h1) (fun γ hγ => L_lower (χ ^ 2) γ hγ)
    (fun w hw => DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ ^ 2) (Or.inl hχ) hw)
  have H := dvp_explicit_of (1760 * (Real.log 40 + 1)) (C + 40) C
    (fun σ hσ t => L_logderiv_341 χ hσ t) zetaHyp1_explicit
    (hyp3_of_core_explicit C coreB hC0)
    (fun γ hγ σ h1 h2 => (coreC γ hγ σ h1 h2).1)
    (fun w hw => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hw)
  have hl40 : 0 ≤ Real.log 40 := Real.log_nonneg (by norm_num)
  have e : 6 * |1760 * (Real.log 40 + 1)| + 4 * |C + 40| + 2 * |C| + 1
      = 6 * (1760 * (Real.log 40 + 1)) + 6 * C + 161 := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith), abs_of_nonneg hC0]; ring
  rw [e] at H
  exact H

#print axioms nt_gen_1_explicit

lemma gz_disk_bound_real3 :
    ∀ w ∈ Metric.closedBall (3/2:ℂ) (29/20),
      ‖gz w‖ ≤ Real.exp (Real.log 120) * ‖gz (3/2:ℂ)‖ := by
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
  have hwre1 : 1/20 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
  have hnw : ‖w‖ ≤ 59/20 := by
    have := norm_add_le (3/2:ℂ) (w - 3/2)
    simp only [add_sub_cancel] at this
    have h32 : ‖(3/2:ℂ)‖ = 3/2 := by norm_num
    linarith
  have hwm1' : ‖w - 1‖ ≤ 39/20 := by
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
  have hq : ‖w‖ / w.re ≤ 59 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have : ‖w - 1‖ * (1 + ‖w‖ / w.re) ≤ 39/20 * 60 :=
    mul_le_mul hwm1' (by linarith) (by positivity) (by norm_num)
  nlinarith

theorem zetaHyp1_grow : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re ≤ 1 / (σ - 1) + 140 * (Real.log 120 + 1) := by
  intro σ hσ1 hσ2
  set z : ℂ := (σ:ℂ) with hz
  have hs01 : (3/2:ℂ) ≠ 1 := by norm_num
  have hgs0 : gz (3/2:ℂ) ≠ 0 := by
    rw [gz_of_ne hs01]
    refine mul_ne_zero (sub_ne_zero.mpr hs01) (riemannZeta_ne_zero_of_one_le_re ?_)
    norm_num
  have hM0 : (0:ℝ) ≤ Real.log 120 := Real.log_nonneg (by norm_num)
  have hzd : ‖z - 3/2‖ ≤ 1/2 := by
    have : z - 3/2 = ((σ - 3/2 : ℝ) : ℂ) := by rw [hz]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzre : z.re = σ := by simp [hz]
  have hzeros : ∀ w ∈ Metric.closedBall (3/2:ℂ) (7/10), gz w = 0 → w.re < z.re := by
    intro w hw hw0
    obtain ⟨hw1, hzw⟩ := gz_zero hw0
    exfalso
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hre := Complex.abs_re_le_norm (w - 3/2)
    have him := Complex.abs_im_le_norm (w - 3/2)
    have hre' : (w - 3/2).re = w.re - 3/2 := by simp
    have him' : (w - 3/2).im = w.im := by simp
    rw [hre'] at hre; rw [him'] at him
    have hwr : 3/5 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
    have hwi : |w.im| ≤ 7/10 := by linarith
    rcases lt_or_ge w.re 1 with hl | hg
    · exact KK.core_zero_free_35_710 w hwr hl hwi hzw
    · exact riemannZeta_ne_zero_of_one_le_re hg hzw
  obtain ⟨hA, -⟩ := landau_entire (r1 := 1/2) (r2 := 7/10) (R := 29/20) (by norm_num) (by norm_num)
    (by norm_num) gz_differentiable hgs0 hM0 gz_disk_bound_real3 hzd hzeros
  have hconst : (8 * (Real.log 120 + 1) * (7/10) / (7/10 - 1/2) ^ 2 : ℝ)
      = 140 * (Real.log 120 + 1) := by norm_num; ring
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


/-- EXPLICIT de la Vallée-Poussin zero-free region for L(s,χ), χ² ≠ 1 (grow fillers, R = 29/20). -/
theorem nt_gen_1_explicit_grow {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ^ 2 ≠ 1) :
    ∀ σ t : ℝ, 2 ≤ |t| →
      1 - (1 / (14 * (6 * (140 * (Real.log 120 + 1))
        + 6 * (140 * (2 * Real.log (52 * (N:ℝ) * (192 * (N:ℝ) ^ 4)) + 4)) + 41))) / Real.log |t| < σ →
      DirichletCharacter.LFunction χ ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hχ1 : χ ≠ 1 := by rintro rfl; exact hχ (one_pow 2)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hK' : (1:ℝ) ≤ 192 * (N:ℝ) ^ 4 := by
    have : (1:ℝ) ≤ (N:ℝ) ^ 4 := one_le_pow₀ hN
    linarith
  set C : ℝ := 140 * (2 * Real.log (52 * (N:ℝ) * (192 * (N:ℝ) ^ 4)) + 4) with hCdef
  have hC0 : 0 ≤ C := by
    have : 0 ≤ Real.log (52 * (N:ℝ) * (192 * (N:ℝ) ^ 4)) := Real.log_nonneg (by nlinarith)
    rw [hCdef]; positivity
  have coreB := landau_core_generic_grow (f := DirichletCharacter.LFunction χ)
    (DirichletCharacter.differentiable_LFunction hχ1) hN hK'
    (fun w h0 h1 => L_growth_raw χ w h0 h1) (fun γ hγ => L_lower χ γ hγ)
    (fun w hw => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hw)
  have coreC := landau_core_generic_grow (f := DirichletCharacter.LFunction (χ ^ 2))
    (DirichletCharacter.differentiable_LFunction hχ) hN hK'
    (fun w h0 h1 => L_growth_raw (χ ^ 2) w h0 h1) (fun γ hγ => L_lower (χ ^ 2) γ hγ)
    (fun w hw => DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ ^ 2) (Or.inl hχ) hw)
  have H := dvp_explicit_of (140 * (Real.log 120 + 1)) (C + 10) C
    (fun σ hσ t => L_logderiv_341 χ hσ t) zetaHyp1_grow
    (hyp3_of_core_grow C coreB hC0)
    (fun γ hγ σ h1 h2 => (coreC γ hγ σ h1 h2).1)
    (fun w hw => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hw)
  have hl : 0 ≤ Real.log 120 := Real.log_nonneg (by norm_num)
  have e : 6 * |140 * (Real.log 120 + 1)| + 4 * |C + 10| + 2 * |C| + 1
      = 6 * (140 * (Real.log 120 + 1)) + 6 * C + 41 := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith), abs_of_nonneg hC0]; ring
  rw [e] at H
  exact H

#print axioms nt_gen_1_explicit_grow
