import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (lam : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (h1 : lam 1 = c) (hm : Monotone lam) : ∀ n : ℕ, 1 ≤ n → 0 < lam n := by
  intro n hn
  have hle := hm (Nat.le_of_lt_succ (Nat.lt_succ_of_le hn))
  rw [h1] at hle
  linarith

#print axioms check_me
