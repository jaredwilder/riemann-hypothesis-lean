import Mathlib

theorem mg_an_explicit_log_sum_small_836b3a562a  : Real.log 1 + Real.log 6 ≤ Real.log 6 + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
