import Mathlib

theorem mg_node_T_rpos_cos_ofReal_cast_f066c2e67a (x : ℝ) : Complex.cos (x:ℂ) = ((Real.cos x : ℝ) : ℂ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
