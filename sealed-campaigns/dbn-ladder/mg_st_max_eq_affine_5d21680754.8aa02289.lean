import Mathlib

theorem mg_st_max_eq_affine_5d21680754 (lam : ℝ) (h : lam ≤ (1:ℝ) / 2) : max 0 (1 - 2 * lam) = 1 - 2 * lam := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
