import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (lam : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (h1 : lam 1 = c) (hm : Monotone lam) : ∀ n : ℕ, 1 ≤ n → 0 < lam n := by
  intro n hn
  have hle : lam 1 ≤ lam n := hm 1 n hn
  rw [h1] at hle
  exact hc.trans_le hle

#print axioms check_me
