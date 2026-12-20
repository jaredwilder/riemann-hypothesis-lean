import Mathlib

set_option maxHeartbeats 1600000

open Complex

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
    have he := NormedSpace.expSeries_div_hasSum_exp (𝕂 := ℝ) ((L n * ‖w‖ : ℝ))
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
    have he := NormedSpace.expSeries_div_hasSum_exp (𝕂 := ℂ) ((((L n : ℝ) : ℂ) * w : ℂ))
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

#print axioms RM06_exp_reexpand
