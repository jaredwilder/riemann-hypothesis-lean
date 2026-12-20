import Mathlib

theorem mg_box_max_left_374814d506 (a b : ℝ) : a ≤ max a b := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
