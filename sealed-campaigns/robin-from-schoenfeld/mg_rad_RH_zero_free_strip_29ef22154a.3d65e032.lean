import Mathlib

theorem mg_rad_RH_zero_free_strip_29ef22154a (σ : ℝ) (hσ : 1 < σ) : 0 < σ - 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
