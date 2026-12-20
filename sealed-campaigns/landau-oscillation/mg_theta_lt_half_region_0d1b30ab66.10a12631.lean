import Mathlib

theorem mg_theta_lt_half_region_0d1b30ab66 (θ : ℝ) (hθ : θ < 0) (s : ℂ) (hs : s.re = 1 / 2) : θ < s.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
