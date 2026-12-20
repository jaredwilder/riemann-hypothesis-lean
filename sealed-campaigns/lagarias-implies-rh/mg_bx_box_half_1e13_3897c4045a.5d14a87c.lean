import Mathlib

theorem mg_bx_box_half_1e13_3897c4045a  : ∀ s : ℂ, 1/1 < s.re → s.re < 1 → |s.im| ≤ 10^13 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
