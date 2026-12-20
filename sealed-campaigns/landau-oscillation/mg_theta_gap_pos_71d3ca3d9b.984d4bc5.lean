import Mathlib

theorem mg_theta_gap_pos_71d3ca3d9b (θ : ℝ) (hθ : θ < 1) : 0 < 1 - θ := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
