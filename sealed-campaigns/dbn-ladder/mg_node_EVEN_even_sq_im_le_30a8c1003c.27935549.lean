import Mathlib

theorem mg_node_EVEN_even_sq_im_le_30a8c1003c (z : ℂ) (B : ℝ) (h : z.im ^ 2 ≤ B) : (-z).im ^ 2 ≤ B := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
