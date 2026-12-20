import Mathlib

theorem mg_bd_c1_closed_604a4e2a67  : 1 / (Real.pi^2/6) - 1 / (Real.pi^4/90) = 6 / Real.pi^2 - 90 / Real.pi^4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
