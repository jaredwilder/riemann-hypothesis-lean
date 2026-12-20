import Mathlib

theorem mg_inv_zeta4_real_972c315e40  : (1 : ℝ) / (Real.pi ^ 4 / 90) = 90 / Real.pi ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
