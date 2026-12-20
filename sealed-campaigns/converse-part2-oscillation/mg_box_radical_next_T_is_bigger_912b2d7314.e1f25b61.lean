import Mathlib

theorem mg_box_radical_next_T_is_bigger_912b2d7314 (T : ℝ) (hT : 0 < T) : T < 4 * T := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
