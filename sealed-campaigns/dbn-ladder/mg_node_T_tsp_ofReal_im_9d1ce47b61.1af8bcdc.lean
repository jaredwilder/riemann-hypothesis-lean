import Mathlib

theorem mg_node_T_tsp_ofReal_im_9d1ce47b61 (x : ℝ) : ((x:ℝ):ℂ).im = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
