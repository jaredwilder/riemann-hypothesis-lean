import Mathlib

theorem mg_weil_one_sub_pos_371c152035 (x : ℝ) (hx : |x| < 1) : 0 < 1 - |x| := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
