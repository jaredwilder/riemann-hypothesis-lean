import Mathlib

theorem mg_w_gauss_pos_925477e150  : ∀ x : ℝ, 0 < Real.exp (-x ^ 4) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
