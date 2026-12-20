import Mathlib

set_option maxHeartbeats 4000000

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


/-- the exponential re-expansion, whole: for nonnegative c n and L n, if Σ c_n exp(L_n |w|) converges then
Σ_k (Σ_n c_n L_n^k / k!) w^k = Σ_n c_n exp(L_n w). (Landau's coefficient identity, the Dirichlet twin of RM05.) -/
theorem RM06_exp_reexpand (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (L : ℕ → ℝ) (hL : ∀ n, 0 ≤ L n) (w : ℂ)
    (hs : Summable (fun n : ℕ => c n * Real.exp (L n * ‖w‖)))
    (hinner : ∀ k : ℕ, Summable (fun n : ℕ => c n * (L n ^ k / (k.factorial : ℝ)))) :
    HasSum (fun k : ℕ => (((∑' n : ℕ, c n * (L n ^ k / (k.factorial : ℝ)) : ℝ)) : ℂ) * w ^ k)
      (∑' n : ℕ, ((c n : ℝ) : ℂ) * Complex.exp (((L n : ℝ) : ℂ) * w)) := by
  -- the real majorant, indexed (n, k)
  set F : ℕ × ℕ → ℝ := fun p => c p.1 * (L p.1 ^ p.2 / (p.2.factorial : ℝ)) * ‖w‖ ^ p.2 with hF
  have hF0 : 0 ≤ F := fun p => by simp only [hF]; have := hc p.1; have := hL p.1; positivity
  have hFrow : ∀ n : ℕ, HasSum (fun k => F (n, k)) (c n * Real.exp (L n * ‖w‖)) := by
    intro n
    have he := NormedSpace.expSeries_div_hasSum_exp ((L n * ‖w‖ : ℝ))
    rw [← Real.exp_eq_exp_ℝ] at he
    convert he.mul_left (c n) using 1
    funext k
    simp only [hF]
    rw [mul_pow]
    ring
  have hFsum : Summable F := by
    rw [summable_prod_of_nonneg hF0]
    exact ⟨fun n => (hFrow n).summable, hs.congr (fun n => ((hFrow n).tsum_eq).symm)⟩
  -- the complex family
  set G : ℕ × ℕ → ℂ := fun p =>
    (((c p.1 * (L p.1 ^ p.2 / (p.2.factorial : ℝ)) : ℝ)) : ℂ) * w ^ p.2 with hG
  have hGnorm : ∀ p, ‖G p‖ = F p := by
    intro p
    simp only [hG, hF, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by have := hc p.1; have := hL p.1; positivity : (0:ℝ) ≤ c p.1)]
    rw [abs_of_nonneg (by have := hL p.1; positivity : (0:ℝ) ≤ L p.1 ^ p.2 / (p.2.factorial : ℝ))]
  have hGsum : Summable G := Summable.of_norm (hFsum.congr (fun p => (hGnorm p).symm))
  have hGrow : ∀ n : ℕ, HasSum (fun k => G (n, k)) (((c n : ℝ) : ℂ) * Complex.exp (((L n : ℝ) : ℂ) * w)) := by
    intro n
    have he := NormedSpace.expSeries_div_hasSum_exp ((((L n : ℝ) : ℂ) * w : ℂ))
    rw [← Complex.exp_eq_exp_ℂ] at he
    have := he.mul_left ((c n : ℝ) : ℂ)
    convert this using 1
    funext k
    simp only [hG]; push_cast; ring
  have hGcol : ∀ k : ℕ, HasSum (fun n => G (n, k))
      ((((∑' n : ℕ, c n * (L n ^ k / (k.factorial : ℝ)) : ℝ)) : ℂ) * w ^ k) := by
    intro k
    have := ((hinner k).hasSum.mapL Complex.ofRealCLM).mul_right (w ^ k)
    simpa [hG, Complex.ofReal_tsum] using this
  have htot_rows := hGsum.hasSum.prod_fiberwise hGrow
  have hGsum' : Summable (G ∘ Prod.swap) := hGsum.comp_injective Prod.swap_injective
  have htot_cols := hGsum'.hasSum.prod_fiberwise (fun k => hGcol k)
  have hswap : ∑' p : ℕ × ℕ, (G ∘ Prod.swap) p = ∑' p : ℕ × ℕ, G p :=
    (Equiv.prodComm ℕ ℕ).tsum_eq G
  rw [hswap] at htot_cols
  rw [htot_rows.tsum_eq]
  exact htot_cols

/-- the Dirichlet-to-exponential bridge, whole: (n+1)^(-s) = (n+1)^(-(σ0+1)) · exp(log(n+1) · ((σ0+1) - s)). -/
theorem RM06_cpow_exp_bridge (n : ℕ) (σ0 : ℝ) (s : ℂ) :
    (((n + 1 : ℕ) : ℂ)) ^ (-s)
      = ((((n + 1 : ℕ) : ℝ) ^ (-(σ0 + 1)) : ℝ) : ℂ)
        * Complex.exp (((Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (((σ0 + 1 : ℝ) : ℂ) - s)) := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
  have hlog : Complex.log (((n + 1 : ℕ) : ℂ)) = ((Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [show (((n + 1 : ℕ) : ℂ)) = ((((n + 1 : ℕ) : ℝ)) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log hpos.le).symm
  rw [Complex.cpow_def_of_ne_zero hne, hlog]
  rw [Real.rpow_def_of_pos hpos, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring


/-- LANDAU'S THEOREM for Dirichlet series with nonnegative coefficients, whole: if Σ c_n (n+1)^(-s) converges to F
for Re s > σ0 and F is analytic on a disc around the real point σ0, the series converges a little left of σ0. -/
theorem RM06_landau_dirichlet (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (σ0 ε : ℝ) (hε : 0 < ε) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (Set.preimage Complex.re (Set.Ioi σ0) ∪ Metric.ball (σ0 : ℂ) ε))
    (hser : ∀ s : ℂ, σ0 < s.re → HasSum (fun n : ℕ => (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) (F s)) :
    ∃ δ > 0, Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-(σ0 - δ))) := by
  set N : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) with hN
  have hNpos : ∀ n, 0 < N n := fun n => by simp only [hN]; positivity
  set L : ℕ → ℝ := fun n => Real.log (N n) with hLdef
  have hL : ∀ n, 0 ≤ L n := fun n => Real.log_nonneg (by simp only [hN]; exact_mod_cast Nat.succ_pos n)
  set c' : ℕ → ℝ := fun n => c n * N n ^ (-(σ0 + 1)) with hc'def
  have hc' : ∀ n, 0 ≤ c' n := fun n => mul_nonneg (hc n) (Real.rpow_nonneg (hNpos n).le _)
  -- the real identity c n N^(-(σ0+1-t)) = c' n exp(L t)
  have hreal_id : ∀ (n : ℕ) (t : ℝ), c n * N n ^ (-(σ0 + 1 - t)) = c' n * Real.exp (L n * t) := by
    intro n t
    simp only [hc'def, hLdef]
    rw [show -(σ0 + 1 - t) = -(σ0 + 1) + t by ring, Real.rpow_add (hNpos n),
      Real.rpow_def_of_pos (hNpos n) t]
    ring
  -- real convergence strictly right of σ0
  have hsR : ∀ t : ℝ, t < 1 → Summable (fun n : ℕ => c' n * Real.exp (L n * t)) := by
    intro t ht
    have hs := hser (((σ0 + 1 - t : ℝ)) : ℂ) (by simp; linarith)
    have hfun : (fun n : ℕ => (((c n * N n ^ (-(σ0 + 1 - t)) : ℝ)) : ℂ))
        = fun n : ℕ => ((c n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-((((σ0 + 1 - t : ℝ)) : ℂ))) := by
      funext n
      rw [Complex.ofReal_mul, Complex.ofReal_cpow (hNpos n).le]
      simp [hN]
    have hR : Summable (fun n : ℕ => c n * N n ^ (-(σ0 + 1 - t))) :=
      Complex.summable_ofReal.mp (hfun ▸ hs.summable)
    exact hR.congr (fun n => hreal_id n t)
  -- columns: c' n L^k / k! <= c' n exp(L/2) 2^k
  have hinner : ∀ k : ℕ, Summable (fun n : ℕ => c' n * (L n ^ k / (k.factorial : ℝ))) := by
    intro k
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hc' n) (by have := hL n; positivity))
      (fun n => ?_) ((hsR (1 / 2) (by norm_num)).mul_right ((2 : ℝ) ^ k))
    have hb := Real.pow_div_factorial_le_exp (L n / 2) (by have := hL n; positivity) k
    have h2 : L n ^ k / (k.factorial : ℝ) = (L n / 2) ^ k / (k.factorial : ℝ) * 2 ^ k := by
      rw [div_pow]; field_simp
    rw [h2]
    calc c' n * ((L n / 2) ^ k / (k.factorial : ℝ) * 2 ^ k)
        ≤ c' n * (Real.exp (L n / 2) * 2 ^ k) := by
          gcongr
          · exact hc' n
      _ = c' n * Real.exp (L n * (1 / 2)) * 2 ^ k := by ring_nf
  -- the power series g(w) = F(σ0 + 1 - w)
  set a : ℕ → ℝ := fun k => ∑' n : ℕ, c' n * (L n ^ k / (k.factorial : ℝ)) with hadef
  have ha : ∀ k, 0 ≤ a k := fun k => tsum_nonneg (fun n => mul_nonneg (hc' n) (by have := hL n; positivity))
  set g : ℂ → ℂ := fun w => F ((((σ0 + 1 : ℝ)) : ℂ) - w) with hgdef
  have hg : DifferentiableOn ℂ g (Metric.ball 0 1 ∪ Metric.ball ((1 : ℝ) : ℂ) ε) := by
    refine hF.comp ((differentiableOn_const _).sub differentiableOn_id) ?_
    intro w hw
    rcases hw with hw | hw
    · left
      simp only [Set.mem_preimage, Set.mem_Ioi, Complex.sub_re, Complex.ofReal_re]
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hre : w.re < 1 := lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt (Complex.abs_re_le_norm w) hw)
      linarith
    · right
      rw [Metric.mem_ball] at hw ⊢
      have hid : (((σ0 + 1 : ℝ)) : ℂ) - w - (σ0 : ℂ) = -(w - ((1 : ℝ) : ℂ)) := by push_cast; ring
      rw [dist_eq_norm, hid, norm_neg, ← dist_eq_norm]
      exact hw
  have hgser : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k => ((a k : ℝ) : ℂ) * w ^ k) (g w) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have H := RM06_exp_reexpand c' hc' L hL w (hsR ‖w‖ hw) hinner
    have hs := hser ((((σ0 + 1 : ℝ)) : ℂ) - w) (by
      simp only [Complex.sub_re, Complex.ofReal_re]
      have := lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt (Complex.abs_re_le_norm w) hw)
      linarith)
    have hterm : ∀ n : ℕ, ((c n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-((((σ0 + 1 : ℝ)) : ℂ) - w))
        = ((c' n : ℝ) : ℂ) * Complex.exp (((L n : ℝ) : ℂ) * w) := by
      intro n
      rw [RM06_cpow_exp_bridge n σ0 ((((σ0 + 1 : ℝ)) : ℂ) - w)]
      simp only [hc'def, hLdef, hN]
      push_cast
      ring_nf
    rw [show g w = ∑' n : ℕ, ((c' n : ℝ) : ℂ) * Complex.exp (((L n : ℝ) : ℂ) * w) by
      rw [hgdef]; simp only; rw [← hs.tsum_eq]; exact tsum_congr hterm]
    exact H
  obtain ⟨δ, hδ, hsum⟩ := RM02_pringsheim a ha 1 ε one_pos hε g (by simpa using hg) hgser
  -- swap back: Σ_k a_k (1+δ)^k < ∞  =>  Σ_n c' n exp(L n (1+δ)) < ∞
  set G : ℕ × ℕ → ℝ := fun p => c' p.2 * (L p.2 ^ p.1 / (p.1.factorial : ℝ)) * (1 + δ) ^ p.1 with hGdef
  have hG0 : 0 ≤ G := fun p => by
    simp only [hGdef]; have := hc' p.2; have := hL p.2; positivity
  have hGs : Summable G := by
    rw [summable_prod_of_nonneg hG0]
    refine ⟨fun k => ?_, ?_⟩
    · have := (hinner k).mul_right ((1 + δ) ^ k)
      exact this
    · refine hsum.congr (fun k => ?_)
      show (∑' n : ℕ, c' n * (L n ^ k / (k.factorial : ℝ))) * (1 + δ) ^ k
        = ∑' n : ℕ, c' n * (L n ^ k / (k.factorial : ℝ)) * (1 + δ) ^ k
      rw [tsum_mul_right]
  have hGs' := hGs.comp_injective Prod.swap_injective
  rw [summable_prod_of_nonneg (f := G ∘ Prod.swap) (fun p => hG0 (Prod.swap p))] at hGs'
  refine ⟨δ, hδ, hGs'.2.congr (fun n => ?_)⟩
  have he := NormedSpace.expSeries_div_hasSum_exp ((L n * (1 + δ) : ℝ))
  rw [← Real.exp_eq_exp_ℝ] at he
  have he2 : HasSum (fun k => G (k, n)) (c' n * Real.exp (L n * (1 + δ))) := by
    convert he.mul_left (c' n) using 1
    funext k; simp only [hGdef]; rw [mul_pow]; ring
  simp only [Function.comp, Prod.swap]
  rw [he2.tsum_eq, ← hreal_id n (1 + δ)]
  congr 2
  ring

open Filter Topology

/-- Landau's abscissa theorem, whole: a nonnegative Dirichlet series whose sum continues analytically along a
thin strip around every real point right of θ converges at every real point right of θ. -/
theorem RM10_landau_abscissa (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (θ σ1 : ℝ) (hθ1 : θ < σ1)
    (h1 : Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ1)))
    (Φ : ℂ → ℂ)
    (hΦ : ∀ a : ℝ, θ < a → ∃ η > 0, DifferentiableOn ℂ Φ {s : ℂ | a - η < s.re ∧ |s.im| < η})
    (hagree : ∀ s : ℂ, σ1 < s.re →
      HasSum (fun n : ℕ => (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) (Φ s)) :
    ∀ σ : ℝ, θ < σ → Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  have hone : ∀ n : ℕ, (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := fun n => by exact_mod_cast Nat.le_add_left 1 n
  have mono : ∀ σ σ' : ℝ, σ ≤ σ' → Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ)) →
      Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ')) := by
    intro σ σ' h hs
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hc n) (by positivity)) (fun n => ?_) hs
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hone n) (by linarith)) (hc n)
  set S : Set ℝ := {σ : ℝ | θ < σ ∧ Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ))} with hSdef
  have hSne : S.Nonempty := ⟨σ1, hθ1, h1⟩
  have hSbdd : BddBelow S := ⟨θ, fun x hx => hx.1.le⟩
  have hσs1 : sInf S ≤ σ1 := csInf_le hSbdd ⟨hθ1, h1⟩
  have above : ∀ σ : ℝ, sInf S < σ → Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
    intro σ hσ
    obtain ⟨x, hxS, hx⟩ := exists_lt_of_csInf_lt hSne hσ
    exact mono x σ hx.le hxS.2
  intro σ hσ
  by_cases hcase : sInf S < σ
  · exact above σ hcase
  exfalso
  set σs := sInf S with hσsdef
  have hθs : θ < σs := lt_of_lt_of_le hσ (not_lt.1 hcase)
  obtain ⟨η, hη, hΦd⟩ := hΦ σs hθs
  have hnorm : ∀ (n : ℕ) (s : ℂ), ‖(c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖
      = c n * ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
    intro n s
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc n),
      Complex.norm_natCast_cpow_of_pos (by omega : 0 < n + 1)]
    simp
  have hsumG : ∀ s : ℂ, σs < s.re → HasSum (fun n : ℕ => (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s))
      (∑' n : ℕ, (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    intro s hs
    exact (Summable.of_norm ((above s.re hs).congr (fun n => (hnorm n s).symm))).hasSum
  have hGd : DifferentiableOn ℂ (fun s : ℂ => ∑' n : ℕ, (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s))
      {s : ℂ | σs < s.re} := by
    intro z hz
    have hz' : σs < z.re := hz
    set U : Set ℂ := {s : ℂ | (σs + z.re) / 2 < s.re} with hUdef
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hzU : z ∈ U := by show (σs + z.re) / 2 < z.re; linarith
    have hd : DifferentiableOn ℂ (fun s : ℂ => ∑' n : ℕ, (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) U := by
      apply Complex.differentiableOn_tsum_of_summable_norm (above ((σs + z.re) / 2) (by linarith))
      · intro n s _
        apply DifferentiableAt.differentiableWithinAt
        apply DifferentiableAt.const_mul
        exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast (Nat.succ_pos n).ne'))
      · exact hU
      · intro n s hs
        have hs' : (σs + z.re) / 2 < s.re := hs
        rw [hnorm]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hone n) (by linarith)) (hc n)
    exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt
  set G : ℂ → ℂ := fun s => ∑' n : ℕ, (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) with hGdef
  -- the identity theorem on the thin half-strip V
  set V : Set ℂ := {s : ℂ | σs < s.re} ∩ ({s : ℂ | s.im < η} ∩ {s : ℂ | -η < s.im}) with hVdef
  have hVo : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im))
  have hVc : IsPreconnected V := ((convex_halfSpace_re_gt σs).inter
    ((convex_halfSpace_im_lt η).inter (convex_halfSpace_im_gt (-η)))).isPreconnected
  have hVstrip : V ⊆ {s : ℂ | σs - η < s.re ∧ |s.im| < η} := by
    intro s hs
    exact ⟨by linarith [hs.1.out], abs_lt.2 ⟨hs.2.2.out, hs.2.1.out⟩⟩
  have hVhalf : V ⊆ {s : ℂ | σs < s.re} := fun s hs => hs.1
  have hz0 : ((σ1 + 1 : ℝ) : ℂ) ∈ V := by
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
  have hev : G =ᶠ[𝓝 ((σ1 + 1 : ℝ) : ℂ)] Φ := by
    have hop : IsOpen {s : ℂ | σ1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hop.mem_nhds (by simp : σ1 < (((σ1 + 1 : ℝ) : ℂ)).re)] with s hs
    have hs' : σ1 < s.re := hs
    exact (hsumG s (by linarith)).unique (hagree s hs')
  have hEq : Set.EqOn G Φ V :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ((hGd.mono hVhalf).analyticOnNhd hVo)
      ((hΦd.mono hVstrip).analyticOnNhd hVo) hVc hz0 hev
  -- the glued function
  set Ft : ℂ → ℂ := fun s => if σs < s.re then G s else Φ s with hFtdef
  have hball : ∀ w ∈ Metric.ball (σs : ℂ) η, σs - η < w.re ∧ |w.im| < η := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1' := Complex.abs_re_le_norm (w - σs)
    have h2' := Complex.abs_im_le_norm (w - σs)
    simp at h1' h2'
    exact ⟨by linarith [(abs_lt.1 (lt_of_le_of_lt h1' hw)).1], lt_of_le_of_lt h2' hw⟩
  have hFtball : ∀ w ∈ Metric.ball (σs : ℂ) η, Ft w = Φ w := by
    intro w hw
    simp only [hFtdef]
    split_ifs with h
    · obtain ⟨_, him⟩ := hball w hw
      exact hEq ⟨h, (abs_lt.1 him).2, (abs_lt.1 him).1⟩
    · rfl
  have hFthalf : ∀ w : ℂ, σs < w.re → Ft w = G w := fun w hw => by simp only [hFtdef]; rw [if_pos hw]
  have hFtd : DifferentiableOn ℂ Ft (Set.preimage Complex.re (Set.Ioi σs) ∪ Metric.ball (σs : ℂ) η) := by
    intro w hw
    rcases hw with hw | hw
    · have hw' : σs < w.re := hw
      have hop : IsOpen {s : ℂ | σs < s.re} := isOpen_lt continuous_const Complex.continuous_re
      have hGa : DifferentiableAt ℂ G w := (hGd w hw').differentiableAt (hop.mem_nhds hw')
      refine (hGa.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hop.mem_nhds hw'] with s hs
      exact hFthalf s hs
    · have hstrip_open : IsOpen {s : ℂ | σs - η < s.re ∧ |s.im| < η} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
      have hΦa : DifferentiableAt ℂ Φ w :=
        (hΦd w (hball w hw)).differentiableAt (hstrip_open.mem_nhds (hball w hw))
      refine (hΦa.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with s hs
      exact hFtball s hs
  have hser : ∀ s : ℂ, σs < s.re → HasSum (fun n : ℕ => (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) (Ft s) := by
    intro s hs
    rw [hFthalf s hs]
    exact hsumG s hs
  obtain ⟨δ, hδ, hsδ⟩ := RM06_landau_dirichlet c hc σs η hη Ft hFtd hser
  set x := max (σs - δ) ((θ + σs) / 2) with hxdef
  have hxS : x ∈ S := ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), mono (σs - δ) x (le_max_left _ _) hsδ⟩
  have hxlt : x < σs := max_lt (by linarith) (by linarith)
  have := csInf_le hSbdd hxS
  linarith

#print axioms RM10_landau_abscissa
