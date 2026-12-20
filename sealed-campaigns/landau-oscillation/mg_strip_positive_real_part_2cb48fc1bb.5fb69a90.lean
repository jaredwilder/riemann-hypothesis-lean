import Mathlib

theorem mg_strip_positive_real_part_2cb48fc1bb (θ : ℝ) (hθ : θ < 1) (h0 : 0 ≤ θ) : 0 < (θ + 1) / 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
