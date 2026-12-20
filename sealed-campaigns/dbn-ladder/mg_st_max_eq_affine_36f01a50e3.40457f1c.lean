import Mathlib

theorem mg_st_max_eq_affine_36f01a50e3 (lam : ℝ) (h : lam ≤ (1:ℝ) / 2) : max 0 (1 - 1 * lam) = 1 - 1 * lam := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
