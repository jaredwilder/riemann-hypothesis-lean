import Mathlib

theorem mg_strip_midpoint_inside_20e07467d2 (θ : ℝ) (hθ : θ < 1) : θ < (θ + 1) / 2 ∧ (θ + 1) / 2 < 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
