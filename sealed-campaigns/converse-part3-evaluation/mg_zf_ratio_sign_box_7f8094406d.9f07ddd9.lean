import Mathlib

theorem mg_zf_ratio_sign_box_7f8094406d (x : ℝ) (hx : 1 ≤ x) : 0 ≤ x - 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
