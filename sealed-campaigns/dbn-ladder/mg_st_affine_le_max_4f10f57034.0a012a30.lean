import Mathlib

theorem mg_st_affine_le_max_4f10f57034 (lam : ℝ) : 1 - 2 * lam ≤ max 0 (1 - 2 * lam) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
