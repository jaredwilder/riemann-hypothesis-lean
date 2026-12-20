import Mathlib

theorem mg_weil_gaussian_square_form_b0f4598324 (a : ℝ) (ha : 0 < a) (t : ℝ) : Real.exp (-a * t^1) = Real.exp (-a * (t^1)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
