import Mathlib

theorem mg_lg_rhs_n1_0ee676c35d  : (harmonic 1 : ℝ) + Real.exp (harmonic 1) * Real.log (harmonic 1) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
