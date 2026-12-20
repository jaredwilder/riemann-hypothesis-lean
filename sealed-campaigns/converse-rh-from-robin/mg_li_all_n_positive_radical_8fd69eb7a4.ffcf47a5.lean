import Mathlib

theorem mg_li_all_n_positive_radical_8fd69eb7a4 (lam : ℕ → ℝ) (hRH : ∀ n : ℕ, 1 ≤ n → 0 < lam n) (n : ℕ) (hn : 1 ≤ n) : lam n ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
