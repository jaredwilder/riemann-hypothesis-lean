import Mathlib

theorem mg_weil_pos_def_nonzero_4567de421e (x y : ℝ) (hx : x ≠ 0) : 0 < x ^ 2 + y ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
