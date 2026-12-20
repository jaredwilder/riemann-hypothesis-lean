import Mathlib

theorem mg_strip_half_inside_ada23c0f4e (θ : ℝ) (h : θ < 1 / 2) : θ < 1 / 1 ∧ (1 / 4 : ℝ) < 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
