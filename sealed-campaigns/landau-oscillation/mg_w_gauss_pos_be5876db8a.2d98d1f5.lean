import Mathlib

theorem mg_w_gauss_pos_be5876db8a  : ∀ x : ℝ, 0 < Real.exp (-x ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
