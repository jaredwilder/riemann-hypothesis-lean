import Mathlib

theorem mg_lag_sqrt_pos_a715e96a1f (x : ℝ) (hx : 0 < x) : 0 < Real.sqrt x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
