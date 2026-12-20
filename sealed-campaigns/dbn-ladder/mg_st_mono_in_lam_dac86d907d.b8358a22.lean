import Mathlib

theorem mg_st_mono_in_lam_dac86d907d (lam mu : ℝ) (h : lam ≤ mu) : max 0 (1 - 4 * mu) ≤ max 0 (1 - 4 * lam) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
