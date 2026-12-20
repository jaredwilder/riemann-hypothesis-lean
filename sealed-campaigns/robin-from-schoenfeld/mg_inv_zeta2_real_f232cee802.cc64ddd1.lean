import Mathlib

theorem mg_inv_zeta2_real_f232cee802  : (1 : ℝ) / (Real.pi ^ 2 / 6) = 6 / Real.pi ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
