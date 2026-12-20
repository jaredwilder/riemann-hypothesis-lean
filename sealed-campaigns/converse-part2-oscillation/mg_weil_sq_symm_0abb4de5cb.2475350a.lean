import Mathlib

theorem mg_weil_sq_symm_0abb4de5cb (a b : ℝ) : (a - b) ^ 2 = (b - a) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
