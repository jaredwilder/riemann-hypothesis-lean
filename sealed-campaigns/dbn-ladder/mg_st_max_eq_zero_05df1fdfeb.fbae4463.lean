import Mathlib

theorem mg_st_max_eq_zero_05df1fdfeb (lam : ℝ) (h : (1:ℝ) / 2 ≤ lam) : max 0 (1 - 4 * lam) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
