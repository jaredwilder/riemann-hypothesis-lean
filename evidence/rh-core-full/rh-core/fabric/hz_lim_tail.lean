
/-- Hardy's boundary limit (1914): with M n α = ∫ t^(2n) (t^2+1/4) cosh(α t) Λ(1/2+it) dt
    = -2 ∫ t^(2n) cosh(α t) Ξ(t) dt, the limit as α → π/4⁻ is (-1)^(n+1) c_n with c_n > 0. -/
def HardyLimitInput : Prop :=
  ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧
    Filter.Tendsto (fun α => ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t))
      (nhdsWithin (Real.pi/4) (Iio (Real.pi/4))) (nhds ((-1)^(n+1) * c))

theorem exists_alpha_of_limit (n : ℕ) (L : ℝ)
    (h : Filter.Tendsto (fun α => ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t))
      (nhdsWithin (Real.pi/4) (Iio (Real.pi/4))) (nhds L)) :
    (L < 0 → ∃ α ∈ Ico 0 (Real.pi/4), ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t) < 0) ∧
    (0 < L → ∃ α ∈ Ico 0 (Real.pi/4), 0 < ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t)) := by
  have hI : Ioo 0 (Real.pi/4) ∈ nhdsWithin (Real.pi/4) (Iio (Real.pi/4)) :=
    Ioo_mem_nhdsLT (by positivity)
  constructor
  · intro hL
    obtain ⟨α, h1, h2⟩ := ((h.eventually (gt_mem_nhds hL)).and hI).exists
    exact ⟨α, ⟨h2.1.le, h2.2⟩, h1⟩
  · intro hL
    obtain ⟨α, h1, h2⟩ := ((h.eventually (lt_mem_nhds hL)).and hI).exists
    exact ⟨α, ⟨h2.1.le, h2.2⟩, h1⟩

theorem sign_of_limit (H : HardyLimitInput) : HardySignInput := by
  intro N
  constructor
  · obtain ⟨c, hc, hl⟩ := H (2*N)
    have hneg : (-1:ℝ)^(2*N+1) * c < 0 := by
      rw [pow_succ, pow_mul]; norm_num; exact hc
    obtain ⟨α, hα, h⟩ := (exists_alpha_of_limit _ _ hl).1 hneg
    exact ⟨2*N, by omega, α, hα, h⟩
  · obtain ⟨c, hc, hl⟩ := H (2*N+1)
    have hpos : 0 < (-1:ℝ)^(2*N+1+1) * c := by
      rw [show 2*N+1+1 = 2*(N+1) by ring, pow_mul]; norm_num; exact hc
    obtain ⟨α, hα, h⟩ := (exists_alpha_of_limit _ _ hl).2 hpos
    exact ⟨2*N+1, by omega, α, hα, h⟩

theorem hardy_of_limit (H : HardyLimitInput) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} :=
  hardy_of_sign (sign_of_limit H)

#print axioms exists_alpha_of_limit
#print axioms sign_of_limit
#print axioms hardy_of_limit
