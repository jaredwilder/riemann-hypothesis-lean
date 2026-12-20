import Mathlib

theorem mg_bx_sigma09_all_t_33d61785a6  : ∀ s : ℂ, 18/5 < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
