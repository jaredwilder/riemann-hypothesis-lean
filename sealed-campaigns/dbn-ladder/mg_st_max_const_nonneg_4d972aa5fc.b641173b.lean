import Mathlib

theorem mg_st_max_const_nonneg_4d972aa5fc  : (0:ℝ) ≤ max 0 (1 - 1 * (1:ℝ)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
