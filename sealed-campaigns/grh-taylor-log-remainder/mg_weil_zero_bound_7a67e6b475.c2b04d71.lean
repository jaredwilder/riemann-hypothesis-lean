import Mathlib

theorem mg_weil_zero_bound_7a67e6b475  : |Real.log (1 - (0:ℝ)) + 0| ≤ |(0:ℝ)| ^ 4 / (1 - |(0:ℝ)|) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
