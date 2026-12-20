import Mathlib

theorem mg_node_EVEN_ea_cast_mul_real_0c081c9a13 (a b : ℝ) : ((a:ℝ):ℂ) * ((b:ℝ):ℂ) = ((a*b:ℝ):ℂ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
