import Mathlib

theorem mg_tsp_lam_nonneg_420de070dd (lam : ℝ) (h : (1:ℝ)/2 ≤ lam) : 0 ≤ lam := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
