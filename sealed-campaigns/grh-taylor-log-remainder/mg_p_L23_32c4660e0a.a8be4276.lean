import Mathlib

theorem mg_p_L23_32c4660e0a (x : ℝ) (hx : |x| < 1) : 0 ≤ |x| ^ 8 / (1 - |x|) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
