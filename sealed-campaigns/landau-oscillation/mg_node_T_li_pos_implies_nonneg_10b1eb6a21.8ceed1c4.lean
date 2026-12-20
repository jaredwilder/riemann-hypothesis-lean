import Mathlib

theorem mg_node_T_li_pos_implies_nonneg_10b1eb6a21 (lam : ℕ → ℝ) (h : ∀ n : ℕ, 1 ≤ n → 0 < lam n) : ∀ n : ℕ, 1 ≤ n → 0 ≤ lam n := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
