import Mathlib

theorem mg_node_T_li_nonzero_of_pos_8573ca60ee (lam : ℕ → ℝ) (h : ∀ n : ℕ, 1 ≤ n → 0 < lam n) : ∀ n : ℕ, 1 ≤ n → lam n ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
