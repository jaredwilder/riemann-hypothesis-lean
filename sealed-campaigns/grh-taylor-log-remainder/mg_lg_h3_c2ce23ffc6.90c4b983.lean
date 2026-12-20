import Mathlib

theorem mg_lg_h3_c2ce23ffc6  : (harmonic 3 : ℝ) = 11 / 6 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
