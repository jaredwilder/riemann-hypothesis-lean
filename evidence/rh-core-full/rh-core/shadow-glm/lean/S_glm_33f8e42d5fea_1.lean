import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (lam : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (h1 : lam 1 = c) (hm : Monotone lam) : ∀ n : ℕ, 1 ≤ n → 0 < lam n := by
  intro n hn
  exact hc.trans_le (hm hn) |>.funext (by rw [h1]) |>.elim
  -- fallback: direct term
  exact hc.trans_le (by rw [h1]; exact hm hn)

#print axioms check_me
