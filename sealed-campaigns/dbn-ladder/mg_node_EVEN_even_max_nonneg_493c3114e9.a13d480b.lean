import Mathlib

theorem mg_node_EVEN_even_max_nonneg_493c3114e9 (lam : ℝ) : 0 ≤ max 0 (1 - 2 * lam) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
