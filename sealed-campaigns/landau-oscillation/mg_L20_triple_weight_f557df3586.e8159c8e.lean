import Mathlib

theorem mg_L20_triple_weight_f557df3586  : ∀ x : ℝ, 0 ≤ 6 * (x - 1) ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
