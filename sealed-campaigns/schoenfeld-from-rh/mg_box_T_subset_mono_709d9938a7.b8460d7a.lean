import Mathlib

theorem mg_box_T_subset_mono_709d9938a7 (T1 T2 : ℝ) (h : T1 ≤ T2) : {t : ℝ | |t| ≤ T1} ⊆ {t : ℝ | |t| ≤ T2} := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
