import Mathlib

theorem mg_L20_triple_weight_eff2b78af3  : ∀ x : ℝ, 0 ≤ 3 * (x - 1) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
