import Mathlib

theorem mg_weil_gauss_at_one_ba05017b9a  : 0 < Real.exp (-(1:ℝ) ^ 4) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
