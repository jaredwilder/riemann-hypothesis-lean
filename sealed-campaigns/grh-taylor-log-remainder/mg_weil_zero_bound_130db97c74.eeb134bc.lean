import Mathlib

theorem mg_weil_zero_bound_130db97c74  : |Real.log (1 - (0:ℝ)) + 0| ≤ |(0:ℝ)| ^ 1 / (1 - |(0:ℝ)|) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
