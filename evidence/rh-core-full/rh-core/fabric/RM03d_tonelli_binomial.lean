-- RM03d: same proof as RM03c, re-sent with a fresh source hash (4x empty replies on RM03c)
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
