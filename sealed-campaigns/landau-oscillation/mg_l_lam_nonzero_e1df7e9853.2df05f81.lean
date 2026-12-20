import Mathlib

theorem mg_l_lam_nonzero_e1df7e9853  : ∀ lam : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 < lam n) → ∀ n : ℕ, 1 ≤ n → lam n ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
