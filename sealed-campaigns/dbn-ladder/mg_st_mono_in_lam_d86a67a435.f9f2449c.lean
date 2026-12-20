import Mathlib

theorem mg_st_mono_in_lam_d86a67a435 (lam mu : ℝ) (h : lam ≤ mu) : max 0 (1 - 1 * mu) ≤ max 0 (1 - 1 * lam) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
