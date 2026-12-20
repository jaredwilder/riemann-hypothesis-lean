import Mathlib

theorem mg_weil_gauss_at_one_33823c7784  : 0 < Real.exp (-(1:ℝ) ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
