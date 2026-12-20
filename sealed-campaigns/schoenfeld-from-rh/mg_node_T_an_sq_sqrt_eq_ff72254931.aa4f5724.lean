import Mathlib

theorem mg_node_T_an_sq_sqrt_eq_ff72254931 (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ^ 2 = x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
