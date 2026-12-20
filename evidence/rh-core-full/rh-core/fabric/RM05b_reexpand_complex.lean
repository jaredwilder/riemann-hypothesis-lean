import Mathlib

set_option maxHeartbeats 1600000

open Complex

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

#print axioms RM05_reexpand_complex
