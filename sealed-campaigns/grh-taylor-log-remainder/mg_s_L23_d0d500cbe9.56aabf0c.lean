import Mathlib

theorem mg_s_L23_d0d500cbe9 (x : ℝ) (hx : |x| < 1) : 0 ≤ |x| ^ 2 / (1 - |x|) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
