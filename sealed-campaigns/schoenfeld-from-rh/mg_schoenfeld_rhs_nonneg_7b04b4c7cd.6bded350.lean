import Mathlib

theorem mg_schoenfeld_rhs_nonneg_7b04b4c7cd (x : ℝ) : 0 ≤ Real.sqrt x * (Real.log x)^4 / (4 * Real.pi) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
