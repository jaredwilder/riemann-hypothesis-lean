import Mathlib

theorem mg_L20_triple_weight_7b157200fc  : ∀ x : ℝ, 0 ≤ 1 * (x - 1) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
