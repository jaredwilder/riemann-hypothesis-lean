import Mathlib

theorem mg_gamma_pos_real_969c91f0cd (x : ℝ) (hx : 0 < x) : 0 < Real.Gamma x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
