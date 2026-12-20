import Mathlib

theorem mg_li_abs_pos_of_pos_0aa6b8d065 (x : ℝ) (hx : 0 < x) : 0 < |x| := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
