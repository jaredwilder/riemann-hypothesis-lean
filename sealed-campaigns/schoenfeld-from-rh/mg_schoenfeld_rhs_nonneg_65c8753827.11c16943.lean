import Mathlib

theorem mg_schoenfeld_rhs_nonneg_65c8753827 (x : ℝ) : 0 ≤ Real.sqrt x * (Real.log x)^4 / (16 * Real.pi) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
