import Mathlib

theorem mg_sqrt_pos_of_599_74b5ad991a (x : ℝ) (hx : 599 ≤ x) : 0 < Real.sqrt x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
