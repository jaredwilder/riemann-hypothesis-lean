import Mathlib

theorem mg_li_n_positive_3c5b07d333 (n : ℕ) (hn : 1 ≤ n) : 0 < 1 + 1 / (1 * (n:ℝ)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
