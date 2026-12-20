import Mathlib

theorem mg_box_zero_free_shifted_half_pla_1e2aabe21c (s : ℂ) (hs : 1 ≤ s.re) (T : ℝ) : riemannZeta s ≠ 0 ∧ |s.im| ≤ T → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
