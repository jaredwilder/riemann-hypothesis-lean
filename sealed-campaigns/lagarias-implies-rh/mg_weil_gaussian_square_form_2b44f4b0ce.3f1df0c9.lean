import Mathlib

theorem mg_weil_gaussian_square_form_2b44f4b0ce (a : ℝ) (ha : 0 < a) (t : ℝ) : Real.exp (-a * t^4) = Real.exp (-a * (t^4)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
