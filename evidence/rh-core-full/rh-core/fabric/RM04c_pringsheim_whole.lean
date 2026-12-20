import Mathlib

set_option maxHeartbeats 800000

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
  have hcoef : ∀ k, (cauchyPowerSeries f (z0 : ℂ) R).coeff k = (b k : ℂ) := by
    sorry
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
    sorry
  refine ⟨h / 4, by positivity, ?_⟩
  have : r + h / 4 = z0 + t := by rw [hz0, ht]; ring
  rw [this]
  exact htonelli

#print axioms RM02_ball_inside
#print axioms RM02_pringsheim
