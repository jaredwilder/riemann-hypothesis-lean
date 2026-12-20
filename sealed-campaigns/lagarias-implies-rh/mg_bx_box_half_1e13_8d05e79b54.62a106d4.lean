import Mathlib

theorem mg_bx_box_half_1e13_8d05e79b54  : ∀ s : ℂ, 1/1 < s.re → s.re < 1 → |s.im| ≤ 20^13 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
