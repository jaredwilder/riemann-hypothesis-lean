import Mathlib

theorem mg_sqA_sq_le_one_iff_abs_c3fc83a1d1 (t : ℝ) : t ^ 2 ≤ 1 ↔ |t| ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
