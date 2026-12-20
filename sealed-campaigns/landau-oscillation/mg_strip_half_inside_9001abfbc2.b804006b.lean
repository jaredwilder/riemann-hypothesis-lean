import Mathlib

theorem mg_strip_half_inside_9001abfbc2 (θ : ℝ) (h : θ < 1 / 2) : θ < 1 / 1 ∧ (1 / 2 : ℝ) < 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
