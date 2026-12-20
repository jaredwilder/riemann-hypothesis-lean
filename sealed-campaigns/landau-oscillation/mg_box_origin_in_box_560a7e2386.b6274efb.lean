import Mathlib

theorem mg_box_origin_in_box_560a7e2386 (T : ℝ) (hT : 0 ≤ T) : |(0 : ℂ).im| ≤ T := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
