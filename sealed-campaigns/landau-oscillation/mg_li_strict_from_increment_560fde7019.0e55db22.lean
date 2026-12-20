import Mathlib

theorem mg_li_strict_from_increment_560fde7019 (lam : ℕ → ℝ) (hinc : ∀ n : ℕ, 1 ≤ n → 0 < lam (n + 1) - lam n) : ∀ n : ℕ, 1 ≤ n → lam n < lam (n + 1) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
