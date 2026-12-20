import Mathlib

theorem mg_weil_gauss_pos_4102404b20  : ∀ t : ℝ, 0 < Real.exp (-(t ^ 1)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
