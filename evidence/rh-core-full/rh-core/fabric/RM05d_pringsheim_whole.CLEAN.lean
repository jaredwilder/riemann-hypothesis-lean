import Mathlib

set_option maxHeartbeats 800000

/-- the binomial re-expansion of a nonnegative power series, whole: if the re-expanded coefficients at x sum
against t^k, then the original series converges at x + t. (Pringsheim's Tonelli step.) -/
theorem RM03_tonelli_binomial (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hb : Summable (fun k : ℕ => (∑' n : ℕ, a n * (n.choose k : ℝ) * x ^ (n - k)) * t ^ k))
    (hinner : ∀ k : ℕ, Summable (fun n : ℕ => a n * (n.choose k : ℝ) * x ^ (n - k))) :
    Summable (fun n : ℕ => a n * (x + t) ^ n) := by
  set F : ℕ × ℕ → ℝ := fun p => a p.2 * (p.2.choose p.1 : ℝ) * x ^ (p.2 - p.1) * t ^ p.1 with hF
  have hF0 : 0 ≤ F := fun p => by
    simp only [hF]; have := ha p.2; positivity
  -- summable over (k, n): inner in n, outer in k
  have hsum : Summable F := by
    rw [summable_prod_of_nonneg hF0]
    refine ⟨fun k => ?_, ?_⟩
    · simpa [hF, mul_comm, mul_assoc, mul_left_comm] using (hinner k).mul_right (t ^ k)
    · refine hb.congr (fun k => ?_)
      simp only [hF]
      rw [tsum_mul_right]
  -- swap to (n, k) and read the outer sum
  have hswap : Summable (F ∘ Prod.swap) := hsum.comp_injective Prod.swap_injective
  have hF0' : 0 ≤ F ∘ Prod.swap := fun p => hF0 (Prod.swap p)
  rw [summable_prod_of_nonneg hF0'] at hswap
  refine hswap.2.congr (fun n => ?_)
  -- for fixed n the k-sum is finite and equals a n * (x + t)^n
  have hzero : ∀ k ∉ Finset.range (n + 1), (F ∘ Prod.swap) (n, k) = 0 := by
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp [hF, Nat.choose_eq_zero_of_lt (by omega : n < k)]
  rw [tsum_eq_sum hzero]
  simp only [Function.comp, Prod.swap, hF]
  rw [add_comm x t, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  ring_nf


/-- the complex re-expansion of a nonnegative power series, whole: if Σ a_n (x + |y|)^n converges, then
Σ_k b_k y^k = Σ_n a_n (x + y)^n with b_k = Σ_n a_n C(n,k) x^(n-k). (Pringsheim's coefficient identity.) -/
theorem RM05_reexpand_complex (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (x : ℝ) (hx : 0 ≤ x) (y : ℂ)
    (hs : Summable (fun n : ℕ => a n * (x + ‖y‖) ^ n))
    (hinner : ∀ k : ℕ, Summable (fun n : ℕ => a n * (n.choose k : ℝ) * x ^ (n - k))) :
    HasSum (fun k : ℕ => (((∑' n : ℕ, a n * (n.choose k : ℝ) * x ^ (n - k) : ℝ)) : ℂ) * y ^ k)
      (∑' n : ℕ, ((a n : ℝ) : ℂ) * ((x : ℂ) + y) ^ n) := by
  -- the real majorant, indexed (n, k)
  set F : ℕ × ℕ → ℝ := fun p => a p.1 * (p.1.choose p.2 : ℝ) * x ^ (p.1 - p.2) * ‖y‖ ^ p.2 with hF
  have hF0 : 0 ≤ F := fun p => by simp only [hF]; have := ha p.1; positivity
  have hFrow : ∀ n : ℕ, HasSum (fun k => F (n, k)) (a n * (x + ‖y‖) ^ n) := by
    intro n
    have hz : ∀ k ∉ Finset.range (n + 1), F (n, k) = 0 := by
      intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [hF, Nat.choose_eq_zero_of_lt (by omega : n < k)]
    convert hasSum_sum_of_ne_finset_zero hz using 1
    all_goals first | infer_instance | skip
    rw [add_comm x, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [hF]; ring
  have hFsum : Summable F := by
    rw [summable_prod_of_nonneg hF0]
    exact ⟨fun n => (hFrow n).summable, hs.congr (fun n => ((hFrow n).tsum_eq).symm)⟩
  -- the complex family, indexed (n, k)
  set G : ℕ × ℕ → ℂ := fun p =>
    (((a p.1 * (p.1.choose p.2 : ℝ) * x ^ (p.1 - p.2) : ℝ)) : ℂ) * y ^ p.2 with hG
  have hGnorm : ∀ p, ‖G p‖ = F p := by
    intro p
    simp only [hG, hF, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by have := ha p.1; positivity)]
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (p.1.choose p.2 : ℝ)), abs_of_nonneg hx]
  have hGsum : Summable G := Summable.of_norm (hFsum.congr (fun p => (hGnorm p).symm))
  -- rows (fixed n): finite, equal a n (x + y)^n
  have hGrow : ∀ n : ℕ, HasSum (fun k => G (n, k)) (((a n : ℝ) : ℂ) * ((x : ℂ) + y) ^ n) := by
    intro n
    have hz : ∀ k ∉ Finset.range (n + 1), G (n, k) = 0 := by
      intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [hG, Nat.choose_eq_zero_of_lt (by omega : n < k)]
    convert hasSum_sum_of_ne_finset_zero hz using 1
    all_goals first | infer_instance | skip
    rw [add_comm (x : ℂ), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [hG]; push_cast; ring
  -- columns (fixed k): Σ_n G(n,k) = b k * y^k
  have hGcol : ∀ k : ℕ, HasSum (fun n => G (n, k))
      ((((∑' n : ℕ, a n * (n.choose k : ℝ) * x ^ (n - k) : ℝ)) : ℂ) * y ^ k) := by
    intro k
    have := ((hinner k).hasSum.mapL Complex.ofRealCLM).mul_right (y ^ k)
    simpa [hG, Complex.ofReal_tsum] using this
  -- assemble: both iterated sums equal the total
  have htot_rows := hGsum.hasSum.prod_fiberwise hGrow
  have hGsum' : Summable (G ∘ Prod.swap) := hGsum.comp_injective Prod.swap_injective
  have htot_cols := hGsum'.hasSum.prod_fiberwise (fun k => hGcol k)
  have hswap : ∑' p : ℕ × ℕ, (G ∘ Prod.swap) p = ∑' p : ℕ × ℕ, G p :=
    (Equiv.prodComm ℕ ℕ).tsum_eq G
  rw [hswap] at htot_cols
  rw [htot_rows.tsum_eq]
  exact htot_cols


open Complex

/-- the geometry: a closed ball around z0 = r - h of radius 3h/2 sits inside ball(r, ε) when 4h ≤ ε -/
theorem RM02_ball_inside (r ε h : ℝ) (hh : 0 < h) (hhe : 4 * h ≤ ε) :
    Metric.closedBall (((r - h : ℝ)) : ℂ) (3 * h / 2) ⊆ Metric.ball (r : ℂ) ε := by
  intro w hw
  rw [Metric.mem_closedBall] at hw
  rw [Metric.mem_ball]
  have hd : dist (((r - h : ℝ)) : ℂ) (r : ℂ) = h := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [show r - h - r = -h by ring, abs_neg, abs_of_pos hh]
  calc dist w (r : ℂ) ≤ dist w (((r - h : ℝ)) : ℂ) + dist (((r - h : ℝ)) : ℂ) (r : ℂ) := dist_triangle _ _ _
    _ ≤ 3 * h / 2 + h := by rw [hd]; linarith
    _ < ε := by linarith

/-- Pringsheim, whole: nonnegative coefficients + analytic across r => the series converges past r. -/
theorem RM02_pringsheim (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r ∪ Metric.ball (r:ℂ) ε))
    (hser : ∀ z ∈ Metric.ball (0:ℂ) r, HasSum (fun n => (a n : ℂ) * z ^ n) (f z)) :
    ∃ δ > 0, Summable (fun n => a n * (r + δ) ^ n) := by
  set h : ℝ := min r ε / 4 with hhdef
  have hm : 0 < min r ε := lt_min hr hε
  have hh0 : 0 < h := by positivity
  have hhr : h < r := by have := min_le_left r ε; linarith
  have hhe : 4 * h ≤ ε := by have := min_le_right r ε; linarith
  set z0 : ℝ := r - h with hz0
  have hz0pos : 0 < z0 := by linarith
  -- f is analytic on the closed ball of radius 3h/2 around z0
  have hd : DifferentiableOn ℂ f (Metric.closedBall (z0 : ℂ) (3 * h / 2)) :=
    hf.mono ((RM02_ball_inside r ε h hh0 hhe).trans Set.subset_union_right)
  set R : NNReal := ⟨3 * h / 2, by positivity⟩ with hR
  have hRpos : (0 : NNReal) < R := by
    rw [← NNReal.coe_pos]; show (0:ℝ) < 3 * h / 2; positivity
  have hps : HasFPowerSeriesOnBall f (cauchyPowerSeries f (z0 : ℂ) R) (z0 : ℂ) R :=
    hd.hasFPowerSeriesOnBall hRpos
  -- the Taylor coefficients at z0 are the nonnegative reals b k = Σ a n C(n,k) z0^(n-k)
  set b : ℕ → ℝ := fun k => ∑' n, a n * (n.choose k : ℝ) * z0 ^ (n - k) with hb
  -- real convergence of Σ a_n (z0 + s)^n for 0 ≤ s ≤ h/2 (inside the original radius r)
  have hreal : ∀ s : ℝ, 0 ≤ s → s ≤ h / 2 → Summable (fun n : ℕ => a n * (z0 + s) ^ n) := by
    intro s hs0 hs1
    have hz : (((z0 + s : ℝ)) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      rw [hz0]; linarith
    have hc := (hser _ hz).summable
    have hfun : (fun n : ℕ => (((a n * (z0 + s) ^ n : ℝ)) : ℂ))
        = fun n : ℕ => ((a n : ℝ) : ℂ) * (((z0 + s : ℝ)) : ℂ) ^ n := by
      funext n; push_cast; ring
    exact Complex.summable_ofReal.mp (hfun ▸ hc)
  -- the columns Σ_n a_n C(n,k) z0^(n-k) converge (comparison with s = h/2)
  have hinner0 : ∀ k : ℕ, Summable (fun n : ℕ => a n * (n.choose k : ℝ) * z0 ^ (n - k)) := by
    intro k
    have hs : (0 : ℝ) < h / 2 := by positivity
    refine Summable.of_nonneg_of_le (fun n => by have := ha n; positivity) (fun n => ?_)
      ((hreal (h / 2) hs.le le_rfl).mul_right (1 / (h / 2) ^ k))
    have hbin : (n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k ≤ (z0 + h / 2) ^ n := by
      by_cases hk : k ≤ n
      · rw [add_pow]
        have hle := Finset.single_le_sum (f := fun m => z0 ^ m * (h / 2) ^ (n - m) * (n.choose m : ℝ))
          (fun m _ => by positivity) (Finset.mem_range.2 (by omega : n - k < n + 1))
        rw [Nat.sub_sub_self hk, Nat.choose_symm hk] at hle
        linarith [hle, show (n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k
          = z0 ^ (n - k) * (h / 2) ^ k * (n.choose k : ℝ) by ring]
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp only [Nat.cast_zero, zero_mul]
        positivity
    have hpow : (0 : ℝ) < (h / 2) ^ k := by positivity
    calc a n * (n.choose k : ℝ) * z0 ^ (n - k)
        = a n * ((n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k) / (h / 2) ^ k := by
          field_simp
      _ ≤ a n * (z0 + h / 2) ^ n / (h / 2) ^ k := by
          gcongr
          · exact ha n
      _ = a n * (z0 + h / 2) ^ n * (1 / (h / 2) ^ k) := by ring
  -- the series with coefficients b k represents f on the disc of radius h/2 around z0
  have hcoef : ∀ k, (cauchyPowerSeries f (z0 : ℂ) R).coeff k = (b k : ℂ) := by
    set q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun k => ((b k : ℝ) : ℂ))
      with hq_def
    set ρ : NNReal := ⟨h / 2, by positivity⟩ with hρ
    have hρpos : (0 : NNReal) < ρ := by
      rw [← NNReal.coe_pos]; show (0:ℝ) < h / 2; positivity
    have hb0 : ∀ k, 0 ≤ b k := fun k => tsum_nonneg (fun n => by have := ha n; positivity)
    have hq : HasFPowerSeriesOnBall f q (z0 : ℂ) ρ := by
      refine ⟨?_, by simpa using hρpos, ?_⟩
      · -- radius: Σ ‖q n‖ (h/2)^n = Σ b n (h/2)^n converges
        apply FormalMultilinearSeries.le_radius_of_summable
        have hn2 : ‖(((h / 2 : ℝ)) : ℂ)‖ = h / 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < h / 2)]
        have H := RM05_reexpand_complex a ha z0 hz0pos.le (((h / 2 : ℝ)) : ℂ)
          (by rw [hn2]; exact hreal (h / 2) (by positivity) le_rfl) hinner0
        have hsC := H.summable
        have hfun : (fun k : ℕ => (((b k * (h / 2) ^ k : ℝ)) : ℂ))
            = fun k : ℕ => (((b k : ℝ)) : ℂ) * ((((h / 2 : ℝ)) : ℂ)) ^ k := by
          funext k; push_cast; ring
        have hsR : Summable (fun k : ℕ => b k * (h / 2) ^ k) :=
          Complex.summable_ofReal.mp (hfun ▸ hsC)
        refine hsR.congr (fun k => ?_)
        rw [hq_def, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hb0 k)]
        rfl
      · intro y hy
        have hny : ‖y‖ < h / 2 := by
          have := EMetric.mem_ball.1 hy
          rw [edist_zero_right] at this
          have h2 : (‖y‖₊ : ENNReal) < (ρ : ENNReal) := this
          rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at h2
          exact h2
        have hs := hreal ‖y‖ (norm_nonneg y) hny.le
        have H := RM05_reexpand_complex a ha z0 hz0pos.le y hs hinner0
        have hzy : (((z0 : ℝ)) : ℂ) + y ∈ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_zero_right]
          calc ‖(((z0 : ℝ)) : ℂ) + y‖ ≤ ‖(((z0 : ℝ)) : ℂ)‖ + ‖y‖ := norm_add_le _ _
            _ = z0 + ‖y‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0pos]
            _ < r := by rw [hz0]; linarith
        rw [(hser _ hzy).tsum_eq] at H
        simp_rw [hq_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
        exact H
    have heq := hps.hasFPowerSeriesAt.eq_formalMultilinearSeries hq.hasFPowerSeriesAt
    intro k
    rw [heq, hq_def, FormalMultilinearSeries.coeff_ofScalars]
  -- the Taylor series converges at t = 5h/4 < 3h/2
  set t : ℝ := 5 * h / 4 with ht
  have htR : ((‖((t : ℝ) : ℂ)‖₊ : NNReal) : ENNReal) < (R : ENNReal) := by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    simp only [nnnorm_real, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_mk]
    rw [abs_of_pos (by positivity)]
    change (5 * h / 4 : ℝ) < 3 * h / 2
    linarith
  have hbt : Summable (fun k => b k * t ^ k) := by
    have hb0 : ∀ k, 0 ≤ b k := fun k => tsum_nonneg (fun n => by have := ha n; positivity)
    have hmem : ((t : ℝ) : ℂ) ∈ EMetric.ball (0 : ℂ) (cauchyPowerSeries f (z0 : ℂ) R).radius :=
      EMetric.mem_ball.2 (lt_of_lt_of_le (by simpa [edist_zero_right] using htR) hps.r_le)
    have hn := (cauchyPowerSeries f (z0 : ℂ) R).summable_norm_apply hmem
    refine hn.congr (fun k => ?_)
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, hcoef k, smul_eq_mul, norm_mul, norm_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hb0 k), abs_of_pos (by positivity : (0:ℝ) < t)]
    ring
  -- Tonelli: Σ_k b_k t^k = Σ_n a_n (z0 + t)^n, all terms nonnegative
  have htonelli : Summable (fun n => a n * (z0 + t) ^ n) := by
    have hinner : ∀ k : ℕ, Summable (fun n : ℕ => a n * (n.choose k : ℝ) * z0 ^ (n - k)) := by
      intro k
      have hs : (0 : ℝ) < h / 2 := by positivity
      have hrs : Summable (fun n : ℕ => a n * (z0 + h / 2) ^ n) := by
        have hz : (((z0 + h / 2 : ℝ)) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
          rw [hz0]; linarith
        have hc := (hser _ hz).summable
        have hfun : (fun n : ℕ => (((a n * (z0 + h / 2) ^ n : ℝ)) : ℂ))
            = fun n : ℕ => ((a n : ℝ) : ℂ) * (((z0 + h / 2 : ℝ)) : ℂ) ^ n := by
          funext n; push_cast; ring
        exact Complex.summable_ofReal.mp (hfun ▸ hc)
      refine Summable.of_nonneg_of_le (fun n => by have := ha n; positivity) (fun n => ?_)
        (hrs.mul_right (1 / (h / 2) ^ k))
      have hbin : (n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k ≤ (z0 + h / 2) ^ n := by
        by_cases hk : k ≤ n
        · rw [add_pow]
          have hle := Finset.single_le_sum (f := fun m => z0 ^ m * (h / 2) ^ (n - m) * (n.choose m : ℝ))
            (fun m _ => by positivity) (Finset.mem_range.2 (by omega : n - k < n + 1))
          rw [Nat.sub_sub_self hk, Nat.choose_symm hk] at hle
          linarith [hle, show (n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k
            = z0 ^ (n - k) * (h / 2) ^ k * (n.choose k : ℝ) by ring]
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp only [Nat.cast_zero, zero_mul]
          positivity
      have hpow : (0 : ℝ) < (h / 2) ^ k := by positivity
      calc a n * (n.choose k : ℝ) * z0 ^ (n - k)
          = a n * ((n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k) / (h / 2) ^ k := by
            field_simp
        _ ≤ a n * (z0 + h / 2) ^ n / (h / 2) ^ k := by
            gcongr
            · exact ha n
        _ = a n * (z0 + h / 2) ^ n * (1 / (h / 2) ^ k) := by ring
    exact RM03_tonelli_binomial a ha z0 t hz0pos.le (by positivity) hbt hinner
  refine ⟨h / 4, by positivity, ?_⟩
  have : r + h / 4 = z0 + t := by rw [hz0, ht]; ring
  rw [this]
  exact htonelli

#print axioms RM02_ball_inside
#print axioms RM02_pringsheim
