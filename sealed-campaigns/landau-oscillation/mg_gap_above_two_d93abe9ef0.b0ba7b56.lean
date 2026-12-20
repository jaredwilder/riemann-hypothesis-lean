import Mathlib

theorem mg_gap_above_two_d93abe9ef0 (x : ℝ) (hx : 2 ≤ x) : 0 < x - 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
