import Mathlib

theorem mg_st_affine_le_max_f570d8be3f (lam : ℝ) : 1 - 1 * lam ≤ max 0 (1 - 1 * lam) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
