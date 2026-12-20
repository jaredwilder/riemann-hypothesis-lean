import Mathlib

theorem mg_node_T_p_L12_3826cc8684 (x : ℝ) : |x| ^ 2 / (1 - |x|) = x ^ 2 / (1 - |x|) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
