import Mathlib

theorem mg_hyp_mono_C_28d8076f18 (C C' y : ℝ) (h : C ≤ C') (hy : 0 ≤ y) : C * y ≤ C' * y := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
