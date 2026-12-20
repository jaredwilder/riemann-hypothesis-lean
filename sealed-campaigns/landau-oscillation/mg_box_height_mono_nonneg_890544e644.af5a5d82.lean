import Mathlib

theorem mg_box_height_mono_nonneg_890544e644 (T1 T2 : ℝ) (h : T1 ≤ T2) (h0 : 0 ≤ T1) : 0 ≤ T2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
