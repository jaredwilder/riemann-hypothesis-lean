import Mathlib

theorem mg_L15_value_at_one_6218d4fc9d  : (1 : ℝ) ^ 4 - 2 * 1 + 1 = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
